// solve.js — a faster drop-in for makefun-diff 1.0.0.
//
// run(input) returns, for every input { old, new }, exactly the patch
// makefun-diff 1.0.0 returns, byte for byte: the same line cutting (after
// every "\n", a trailing line without one is a line too), the same common
// prefix/suffix trim, the same Myers greedy search with make.fun's
// tie-break (the candidate further into the old text, and the deletion
// when a deletion and an insertion reach the same point), and the same
// patch text (header line, hunks with 3 lines of context, runs at most 6
// kept lines apart sharing a hunk, "%" after a line that ends its text
// without a newline).
//
// The speed comes from the machinery, not from a different answer:
//   - lines are interned to integer ids once, so the search compares
//     integers instead of strings;
//   - the search runs on typed arrays and allocates nothing per step —
//     where the reference builds a path object for every (edits, diagonal)
//     step, this keeps only the furthest point per diagonal, snapshots
//     each level's frontier, and rebuilds the winning path's runs by
//     walking the snapshots back with the same choice rule.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/**
 * A text's lines as integer ids (shared intern map across both texts, so
 * equal lines get equal ids), plus each line's start offset; line i is
 * text.slice(starts[i], starts[i + 1]).
 */
function splitLines(text, intern) {
  const len = text.length;
  const ids = [];
  const starts = [];
  let start = 0;
  for (let i = 0; i < len; i++) {
    if (text.charCodeAt(i) === 10) {
      starts.push(start);
      const line = text.slice(start, i + 1);
      let id = intern.get(line);
      if (id === undefined) {
        id = intern.size;
        intern.set(line, id);
      }
      ids.push(id);
      start = i + 1;
    }
  }
  if (start < len) {
    starts.push(start);
    const line = text.slice(start);
    let id = intern.get(line);
    if (id === undefined) {
      id = intern.size;
      intern.set(line, id);
    }
    ids.push(id);
  }
  starts.push(len);
  return { ids: Int32Array.from(ids), starts: Int32Array.from(starts) };
}

/**
 * The edit runs of A into B (arrays of line ids), as [kind, count] pairs
 * in order — the exact script of the reference's greedy Myers search.
 */
function editRuns(A, B) {
  const n = A.length;
  const m = B.length;
  if (n === 0 && m === 0) return [];

  const maxD = n + m;
  // snaps[d] = the frontier after level d: the furthest old-lines-consumed
  // for each diagonal k = -d..d at index k + d; -1 marks "no path reaches
  // this diagonal". Each level is computed straight into its segment, from
  // the previous level's segment alone.
  const snaps = [];

  // Level 0: the snake from the start along diagonal 0.
  let x0 = 0;
  while (x0 < n && x0 < m && A[x0] === B[x0]) x0++;
  snaps.push(Int32Array.of(x0));
  let winD = x0 >= n && x0 >= m ? 0 : -1;
  let winK = 0;

  for (let d = 1; winD < 0 && d <= maxD; d++) {
    const prev = snaps[d - 1];
    const prevLen = prev.length;
    const cur = new Int32Array(2 * d + 1);
    for (let k = -d; k <= d; k += 2) {
      // Diagonal k - 1 sits at prev index k + d - 2, diagonal k + 1 at
      // prev index k + d; outside the segment there is no path.
      const iR = k + d - 2;
      const iA = k + d;
      const xR = iR >= 0 && iR < prevLen ? prev[iR] : -1; // a deletion extends it
      const xA = iA >= 0 && iA < prevLen ? prev[iA] : -1; // an insertion extends it
      const canRemove = xR !== -1 && xR < n;
      const canAdd = xA !== -1 && xA - (k + 1) < m;
      let nx;
      if (canRemove && (!canAdd || xR + 1 >= xA)) {
        nx = xR + 1; // deletion: one more old line consumed
      } else if (canAdd) {
        nx = xA; // insertion: old position unchanged
      } else {
        cur[k + d] = -1;
        continue;
      }
      let x = nx;
      let y = nx - k;
      while (x < n && y < m && A[x] === B[y]) {
        x++;
        y++;
      }
      cur[k + d] = x;
      if (x >= n && y >= m) {
        winD = d;
        winK = k;
        break;
      }
    }
    if (winD < 0) snaps.push(cur);
  }
  if (winD < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk the snapshots back from the winning point, replaying the same
  // choice at every level; runs accumulate in reverse, merged on the fly.
  const runsRev = [];
  const pushRev = (kind, count) => {
    if (count <= 0) return;
    const last = runsRev[runsRev.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else runsRev.push([kind, count]);
  };
  let bx = n;
  let bk = winK;
  for (let d = winD; d >= 1; d--) {
    const prev = snaps[d - 1];
    const base = d - 1; // entry for diagonal j is prev[j + base]
    const xR = bk - 1 >= -base ? prev[bk - 1 + base] : -1;
    const xA = bk + 1 <= base ? prev[bk + 1 + base] : -1;
    const canRemove = xR !== -1 && xR < n;
    const canAdd = xA !== -1 && xA - (bk + 1) < m;
    const byDeletion = canRemove ? xR + 1 : -2;
    const byInsertion = canAdd ? xA : -2;
    if (byDeletion >= byInsertion) {
      pushRev(KEEP, bx - (xR + 1));
      pushRev(DELETE, 1);
      bx = xR;
      bk = bk - 1;
    } else {
      pushRev(KEEP, bx - xA);
      pushRev(INSERT, 1);
      bx = xA;
      bk = bk + 1;
    }
  }
  pushRev(KEEP, bx); // the level-0 snake (bx old lines, on diagonal 0)
  runsRev.reverse();
  return runsRev;
}

/** makefun-diff 1.0.0's patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const intern = new Map();
  const A = splitLines(input.old, intern);
  const B = splitLines(input.new, intern);
  const a = A.ids;
  const b = B.ids;
  const n = a.length;
  const m = b.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else runs.push([kind, count]);
  };
  pushRun(KEEP, prefix);
  for (const r of editRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix))) pushRun(r[0], r[1]);
  pushRun(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between
  // two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const [kind, count] of runs) {
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const lineOf = (side, i) => {
    const s = side.starts;
    return side.text.slice(s[i], s[i + 1]);
  };
  const written = (op, side, i) => {
    const line = lineOf(side, i);
    return line.endsWith('\n') ? op + line : `${op}${line}\n%\n`;
  };
  const oldSide = { text: input.old, starts: A.starts };
  const newSide = { text: input.new, starts: B.starts };

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', oldSide, at));
      for (let i = 0; i < c.dels; i++) out.push(written('-', oldSide, c.o + i));
      for (let i = 0; i < c.ins; i++) out.push(written('+', newSide, c.p + i));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', oldSide, at));
  }
  return out.join('');
}
