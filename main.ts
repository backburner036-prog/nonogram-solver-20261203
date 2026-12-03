// Nonogram solver — written from scratch for make.fun's
// "Build the best nonogram solver, 2 December 2026" bounty.
// Technique: exact DP line solving, constraint propagation to a fixed
// point, then depth-first search branching on the placements of the
// most constrained line (fewest consistent placements). Fully
// deterministic: fixed order everywhere, work counted in line solves
// and search nodes, never the wall clock, no randomness, no network.
//
// Usage: node main.ts  (reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the directories, as the kit's local runs do).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budget, counted in line solves, shared by the whole set so the
// total work stays bounded no matter how the set is drawn. A line solve
// is O(blocks * length), so this caps the run far inside the 60 s wall
// on any machine the grader uses. Each puzzle also gets its own smaller
// budget, so one hard puzzle cannot eat the whole set's allowance and
// starve the nine others.
const TOTAL_LINE_BUDGET = 900000;
const PER_PUZZLE_LINE_BUDGET = 150000;
let lineSolves = 0;
let puzzleLineStart = 0;
// Hard cap on lineSolves used only while a probe trial runs, so one
// trial can never eat the whole puzzle budget. -1 means no cap.
let hardCap = -1;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clue = (l: string): number[] => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height!).map(clue);
  const cols = lines.slice(1 + height!, 1 + height! + width!).map(clue);
  return { width: width!, height: height!, rows, cols };
}

// ---------------------------------------------------------------------------
// Exact line analysis.
//
// For one line (cells: UNKNOWN/FILLED/EMPTY) against its clue, work out
// which cells are forced. Two dynamic-programming tables say, for every
// split of the blocks and every split of the line, whether the blocks
// before the split fit in the line before the split and the blocks after
// it fit in the line after it:
//   pre[j][i]  — blocks 0..j-1 fit inside cells [0, i)
//   suf[j][i]  — blocks j..k-1 fit inside cells [i, L)
// A cell can be empty when some split puts it between the two halves,
// and can be filled when some block has a legal placement covering it.
// A cell that can only be one way is forced; a line with no legal
// placement at all is a contradiction. Writes forced cells into `out`
// (same length as `cells`, values UNKNOWN/FILLED/EMPTY) and returns
// false on contradiction, true otherwise. `changed` counts newly forced
// cells, so the caller knows whether propagation made progress.
// ---------------------------------------------------------------------------
// Reusable scratch for the DP tables, grown on demand: line solving
// runs millions of times inside a search, so allocating fresh tables
// per call would drown the run in garbage collection.
let preBuf = new Uint8Array(0);
let sufBuf = new Uint8Array(0);
let ebBuf = new Int32Array(0);
let fbBuf = new Int32Array(0);
let ceBuf = new Uint8Array(0);
let cfBuf = new Uint8Array(0);
let fmBuf = new Int32Array(0);

function analyseLine(
  cells: Int8Array,
  clue: number[],
  out: Int8Array,
): { ok: boolean; changed: number } {
  const L = cells.length;
  const k = clue.length;
  lineSolves++;

  // Prefix counts of EMPTY / FILLED, for O(1) range tests.
  if (ebBuf.length < L + 1) {
    ebBuf = new Int32Array(L + 1);
    fbBuf = new Int32Array(L + 1);
  }
  const emptyBefore = ebBuf;
  const filledBefore = fbBuf;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (cells[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const hasEmpty = (a: number, b: number): boolean => emptyBefore[b] - emptyBefore[a] > 0;
  const hasFilled = (a: number, b: number): boolean => filledBefore[b] - filledBefore[a] > 0;

  // pre[j * (L + 1) + i]: first j blocks fit in [0, i).
  const W = L + 1;
  if (preBuf.length < (k + 1) * W) preBuf = new Uint8Array((k + 1) * W);
  const pre = preBuf;
  // The tables are reused across calls, and the recurrence below never
  // writes pre[j][0] (j >= 1) — no block fits in an empty prefix — so
  // zero it explicitly instead of trusting a stale value from an
  // earlier, longer line. A stale 1 here invents deductions that are
  // not forced and prunes the true solution out of the search.
  for (let j = 1; j <= k; j++) pre[j * W] = 0;
  for (let i = 0; i <= L; i++) pre[i] = hasFilled(0, i) ? 0 : 1;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    for (let i = 1; i <= L; i++) {
      let ok = pre[j * W + i - 1] === 1 && cells[i - 1] !== FILLED;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && !hasEmpty(s, i)) {
          ok =
            j === 1
              ? pre[s] === 1
              : s >= 1 && cells[s - 1] !== FILLED && pre[(j - 1) * W + s - 1] === 1;
        }
      }
      pre[j * W + i] = ok ? 1 : 0;
    }
  }
  if (pre[k * W + L] !== 1) return { ok: false, changed: 0 };

  // suf[j * (L + 2) + i]: blocks j..k-1 fit in [i, L).
  const W2 = L + 2;
  if (sufBuf.length < (k + 1) * W2) sufBuf = new Uint8Array((k + 1) * W2);
  const suf = sufBuf;
  // Same staleness trap as pre: the recurrence never writes suf[j][L]
  // (j < k) — no block fits in an empty suffix — so zero it explicitly.
  for (let j = 0; j < k; j++) suf[j * W2 + L] = 0;
  for (let i = 0; i <= L; i++) suf[k * W2 + i] = hasFilled(i, L) ? 0 : 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    for (let i = L - 1; i >= 0; i--) {
      let ok = cells[i] !== FILLED && suf[j * W2 + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && !hasEmpty(i, e)) {
          ok =
            j === k - 1
              ? suf[k * W2 + e] === 1
              : e < L && cells[e] !== FILLED && suf[(j + 1) * W2 + e + 1] === 1;
        }
      }
      suf[j * W2 + i] = ok ? 1 : 0;
    }
  }

  // A cell can be empty when a block split straddles it.
  if (ceBuf.length < L) {
    ceBuf = new Uint8Array(L);
    cfBuf = new Uint8Array(L);
  }
  const canEmpty = ceBuf;
  const canFill = cfBuf;
  canEmpty.fill(0, 0, L);
  canFill.fill(0, 0, L);
  for (let c = 0; c < L; c++) {
    for (let j = 0; j <= k; j++) {
      if (pre[j * W + c] === 1 && suf[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // A cell can be filled when some block has a legal placement over it.
  // Legal placements are collected with a difference array (one range
  // add per placement, one sweep after), not a loop over every covered
  // cell per placement.
  if (fmBuf.length < L + 1) fmBuf = new Int32Array(L + 1);
  const fillMark = fmBuf;
  fillMark.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let s = 0; s + len <= L; s++) {
      if (hasEmpty(s, s + len)) continue;
      const left =
        j === 0
          ? pre[s] === 1
          : s >= 1 && cells[s - 1] !== FILLED && pre[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1
          ? suf[k * W2 + e] === 1
          : e < L && cells[e] !== FILLED && suf[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    if (run > 0) canFill[c] = 1;
  }

  let changed = 0;
  for (let c = 0; c < L; c++) {
    if (cells[c] !== UNKNOWN) {
      out[c] = cells[c];
      continue;
    }
    const f = canFill[c] === 1;
    const e = canEmpty[c] === 1;
    if (!f && !e) return { ok: false, changed: 0 };
    if (f && !e) {
      out[c] = FILLED;
      changed++;
    } else if (e && !f) {
      out[c] = EMPTY;
      changed++;
    } else {
      out[c] = UNKNOWN;
    }
  }
  return { ok: true, changed };
}

// ---------------------------------------------------------------------------
// Propagation to a fixed point over the grid. Returns 'solved' | 'stuck' |
// 'contradiction'. `grid` is mutated.
//
// `seed` names the lines that may have new information. With no seed
// every line is dirty (a fresh grid). With a seed only those lines start
// dirty: every other line is already at a fixed point for the cells it
// shares with this grid, so only lines through a changed cell can learn
// anything new. Seeding is what makes probing affordable — a trial that
// sets one cell seeds just its row and column instead of re-solving all
// ~130 lines — and what keeps a search node cheap, since a child grid
// differs from its parent only along the branched line.
// ---------------------------------------------------------------------------
interface Seed {
  rows: number[];
  cols: number[];
}

function propagate(p: Puzzle, grid: Int8Array, seed: Seed | null = null): string {
  const W = p.width;
  const H = p.height;
  const scratch = new Int8Array(Math.max(W, H));
  const solvedLine = new Int8Array(Math.max(W, H));
  const rowDirty = new Uint8Array(H);
  const colDirty = new Uint8Array(W);
  // Worklist as a simple stack of line ids: rows 0..H-1, cols H..H+W-1.
  const stack: number[] = [];
  if (seed === null) {
    rowDirty.fill(1);
    colDirty.fill(1);
    for (let y = H - 1; y >= 0; y--) stack.push(y);
    for (let x = W - 1; x >= 0; x--) stack.push(H + x);
  } else {
    for (const y of seed.rows) {
      if (rowDirty[y] === 0) {
        rowDirty[y] = 1;
        stack.push(y);
      }
    }
    for (const x of seed.cols) {
      if (colDirty[x] === 0) {
        colDirty[x] = 1;
        stack.push(H + x);
      }
    }
  }

  while (stack.length > 0) {
    if (lineSolves >= TOTAL_LINE_BUDGET) return 'stuck';
    if (lineSolves - puzzleLineStart >= PER_PUZZLE_LINE_BUDGET) return 'stuck';
    if (hardCap >= 0 && lineSolves >= hardCap) return 'stuck';
    const id = stack.pop()!;
    const isRow = id < H;
    const idx = isRow ? id : id - H;
    const len = isRow ? W : H;
    const clue = isRow ? p.rows[idx]! : p.cols[idx]!;
    for (let c = 0; c < len; c++) {
      scratch[c] = isRow ? grid[idx * W + c]! : grid[c * W + idx]!;
    }
    const r = analyseLine(scratch.subarray(0, len), clue, solvedLine);
    if (!r.ok) return 'contradiction';
    if (isRow) rowDirty[idx] = 0;
    else colDirty[idx] = 0;
    for (let c = 0; c < len; c++) {
      const v = solvedLine[c]!;
      if (v === UNKNOWN || scratch[c] === v) continue;
      if (isRow) {
        grid[idx * W + c] = v;
        if (colDirty[c] === 0) {
          colDirty[c] = 1;
          stack.push(H + c);
        }
      } else {
        grid[c * W + idx] = v;
        if (rowDirty[c] === 0) {
          rowDirty[c] = 1;
          stack.push(c);
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

// ---------------------------------------------------------------------------
// Enumerate the full placements of one line consistent with its known
// cells, up to `cap` of them. A placement is a complete line (every cell
// FILLED or EMPTY). Enumerated in reading order, so the order is fixed.
// The enumeration itself is work-bounded: a line with almost no legal
// placement can still hide an enormous dead search tree behind it, so
// the recursion counts its steps and aborts past ENUM_STEP_BUDGET,
// returning false. The caller then treats the line as unusable for
// branching instead of hanging on it. The step count is deterministic,
// so two runs agree.
const ENUM_STEP_BUDGET = 2000;

function enumeratePlacements(
  cells: Int8Array,
  clue: number[],
  cap: number,
  out: Int8Array[],
): boolean {
  const L = cells.length;
  const k = clue.length;
  const cur = new Int8Array(L).fill(EMPTY);
  let steps = 0;
  const rec = (j: number, i: number): boolean => {
    if (out.length >= cap) return true;
    if (++steps > ENUM_STEP_BUDGET) return false;
    if (j === k) {
      for (let c = i; c < L; c++) if (cells[c] === FILLED) return true;
      out.push(cur.slice());
      return true;
    }
    const len = clue[j]!;
    for (let s = i; s + len <= L; s++) {
      let gapOk = true;
      for (let c = i; c < s; c++) {
        if (cells[c] === FILLED) {
          gapOk = false;
          break;
        }
      }
      if (!gapOk) break; // any later start keeps this filled cell in the gap
      let blockOk = true;
      for (let c = s; c < s + len; c++) {
        if (cells[c] === EMPTY) {
          blockOk = false;
          break;
        }
      }
      if (blockOk) {
        for (let c = s; c < s + len; c++) cur[c] = FILLED;
        if (!rec(j + 1, s + len + 1)) return false;
        for (let c = s; c < s + len; c++) cur[c] = EMPTY;
        if (out.length >= cap) return true;
      }
    }
    return true;
  };
  return rec(0, 0);
}

// ---------------------------------------------------------------------------
// Probing at the root: for every unknown cell, try it filled and try it
// empty, each on a copy with propagation. Three outcomes, all useful:
//   - one value contradicts: the cell is the other value, and the
//     surviving trial's whole grid is adopted — its propagated
//     deductions are all sound, since the value is proven;
//   - both contradict: the puzzle as assumed is impossible;
//   - neither contradicts: every cell the two trials agree on is fixed
//     anyway (intersection) — the cell's value may stay open, but the
//     two futures agree on much else, and that is fixed for free.
// A trial that only stalls is inconclusive and costs nothing but its own
// capped work. Runs in row-major cell order, so it is deterministic.
// ---------------------------------------------------------------------------
const TRIAL_BUDGET = 3000;

// Probing, generalised. `targets` lists the cell indices to probe (row
// major); with none given, every unknown cell is probed. `maxPasses`
// repeats passes until a pass fixes nothing. `workCap` is an absolute
// lineSolves ceiling (-1: only the per-puzzle budget applies). Returns
// 'solved' | 'contradiction' | 'stuck'. The root calls it over all cells
// with several passes; a search node calls it over its branch line's
// cells with one pass and a small work cap.
function probe(
  p: Puzzle,
  grid: Int8Array,
  targets: number[] | null,
  maxPasses: number,
  workCap: number,
): string {
  const W = p.width;
  for (let pass = 0; pass < maxPasses; pass++) {
    let changed = false;
    const cellsToProbe: number[] =
      targets ?? Array.from({ length: grid.length }, (_, i) => i);
    for (const idx of cellsToProbe) {
      if (grid[idx] !== UNKNOWN) continue;
      if (workCap >= 0 && lineSolves >= workCap) return 'stuck';
      if (lineSolves - puzzleLineStart >= PER_PUZZLE_LINE_BUDGET) return 'stuck';
      const y = Math.floor(idx / W);
      const x = idx % W;
      const trialA = grid.slice();
      trialA[idx] = FILLED;
      hardCap = lineSolves + TRIAL_BUDGET;
      const stA = propagate(p, trialA, { rows: [y], cols: [x] });
      hardCap = -1;
      if (stA === 'solved') {
        grid.set(trialA);
        return 'solved';
      }
      const trialB = grid.slice();
      trialB[idx] = EMPTY;
      hardCap = lineSolves + TRIAL_BUDGET;
      const stB = propagate(p, trialB, { rows: [y], cols: [x] });
      hardCap = -1;
      if (stB === 'solved' && stA === 'contradiction') {
        grid.set(trialB);
        return 'solved';
      }
      if (stA === 'contradiction' && stB === 'contradiction') return 'contradiction';
      if (stA === 'contradiction') {
        grid.set(trialB);
        changed = true;
        continue;
      }
      if (stB === 'contradiction') {
        grid.set(trialA);
        changed = true;
        continue;
      }
      // Neither trial contradicts: fix every cell both trials agree on.
      let any = false;
      const seedRows: number[] = [];
      const seedCols: number[] = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && trialA[i] !== UNKNOWN && trialA[i] === trialB[i]) {
          grid[i] = trialA[i];
          any = true;
          seedRows.push(Math.floor(i / W));
          seedCols.push(i % W);
        }
      }
      if (any) {
        changed = true;
        const st = propagate(p, grid, { rows: seedRows, cols: seedCols });
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
      }
    }
    if (!changed) break;
  }
  return 'stuck';
}

function probeRoot(p: Puzzle, grid: Int8Array): boolean {
  return probe(p, grid, null, 6, -1) === 'solved';
}

// ---------------------------------------------------------------------------
// Depth-first search. At each node: propagate, then branch on the
// placements of the line with the fewest unknown cells. Branching on
// whole-line placements prunes far harder than branching on single
// cells, because each placement fixes an entire row or column at once.
// Node budget is counted in search nodes, never the clock, so two runs
// agree exactly.
// ---------------------------------------------------------------------------
let searchNodes = 0;
const NODE_BUDGET = 30000;
const PLACEMENT_CAP = 64;
// Probing inside the search: the shallow nodes decide the most, so the
// first few depths get one probing pass each, capped in work. Deeper
// nodes rely on plain propagation + branching. Measured on the practice
// set, node probing did not solve any additional puzzle and burned the
// search budget instead, so it stays off (depth -1); the root probe
// above carries the probing.
const NODE_PROBE_DEPTH = -1;
const NODE_PROBE_BUDGET = 3000;

function search(
  p: Puzzle,
  grid: Int8Array,
  seed: Seed | null = null,
  depth: number = 0,
): Int8Array | null {
  const status = propagate(p, grid, seed);
  if (status === 'solved') return grid;
  if (status === 'contradiction') return null;
  if (
    searchNodes >= NODE_BUDGET ||
    lineSolves >= TOTAL_LINE_BUDGET ||
    lineSolves - puzzleLineStart >= PER_PUZZLE_LINE_BUDGET
  ) {
    return null;
  }
  searchNodes++;
  if (depth <= NODE_PROBE_DEPTH) {
    const ps = probe(p, grid, null, 1, lineSolves + NODE_PROBE_BUDGET);
    if (ps === 'solved') return grid;
    if (ps === 'contradiction') return null;
    if (
      searchNodes >= NODE_BUDGET ||
      lineSolves >= TOTAL_LINE_BUDGET ||
      lineSolves - puzzleLineStart >= PER_PUZZLE_LINE_BUDGET
    ) {
      return null;
    }
  }

  const W = p.width;
  const H = p.height;
  const line = new Int8Array(Math.max(W, H));

  // Branch-line choice, two stages. First, cheaply: the rows/columns
  // with the fewest unknown cells are the most constrained candidates —
  // keep the best few (rows first, ties by earlier line, so the choice
  // stays deterministic). Then, only for those candidates, enumerate
  // placements and branch on the line with the fewest of them.
  // Enumerating every line at every node stalls the search (the first
  // version's failure); enumerating one arbitrarily-constrained line
  // branches weakly (the second version's failure). A small candidate
  // set gets the strong branch at a bounded cost.
  const CANDIDATES = 5;
  const candUnknown: number[] = [];
  const candIsRow: boolean[] = [];
  const candIdx: number[] = [];
  const offer = (isRow: boolean, idx: number, n: number): void => {
    if (n === 0) return;
    let at = candUnknown.length;
    for (let i = 0; i < candUnknown.length; i++) {
      if (n < candUnknown[i]!) {
        at = i;
        break;
      }
    }
    if (at >= CANDIDATES) return;
    candUnknown.splice(at, 0, n);
    candIsRow.splice(at, 0, isRow);
    candIdx.splice(at, 0, idx);
    if (candUnknown.length > CANDIDATES) {
      candUnknown.pop();
      candIsRow.pop();
      candIdx.pop();
    }
  };
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    offer(true, y, n);
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    offer(false, x, n);
  }
  if (candIdx.length === 0) return null;

  let bestCount = PLACEMENT_CAP + 1;
  let bestIsRow = candIsRow[0]!;
  let bestIdx = candIdx[0]!;
  let bestPlacements: Int8Array[] = [];
  let bestLen = bestIsRow ? W : H;
  for (let t = 0; t < candIdx.length; t++) {
    const isRow = candIsRow[t]!;
    const idx = candIdx[t]!;
    const len = isRow ? W : H;
    for (let c = 0; c < len; c++) {
      line[c] = isRow ? grid[idx * W + c]! : grid[c * W + idx]!;
    }
    const found: Int8Array[] = [];
    const done = enumeratePlacements(
      line.subarray(0, len),
      isRow ? p.rows[idx]! : p.cols[idx]!,
      Math.min(bestCount, PLACEMENT_CAP + 1),
      found,
    );
    if (!done) continue; // enumeration too big: not a usable branch line
    if (found.length === 0) return null; // contradiction
    if (found.length < bestCount) {
      bestCount = found.length;
      bestIsRow = isRow;
      bestIdx = idx;
      bestPlacements = found;
      bestLen = len;
      if (bestCount <= 2) break;
    }
  }

  const len = bestLen;
  for (let c = 0; c < len; c++) {
    line[c] = bestIsRow ? grid[bestIdx * W + c]! : grid[c * W + bestIdx]!;
  }
  const view = line.subarray(0, len);

  // Branch on the whole-line placements of the chosen line. Each
  // placement fixes an entire row or column at once, which prunes far
  // harder than branching on single cells. Placements are tried in
  // consensus order: a placement scores a point per cell where it agrees
  // with the majority of the line's placements, so the placement closest
  // to what most placements agree on goes first. The planted grid's
  // placement is one of these, and the consensus is a strong prior for
  // which one — trying it first keeps the search from wandering deep
  // into wrong subtrees. The sort is stable, so ties keep enumeration
  // order and the run stays deterministic.
  if (bestPlacements.length > 0 && bestCount <= PLACEMENT_CAP) {
    const fillCount = new Int32Array(len);
    for (const pl of bestPlacements) {
      for (let c = 0; c < len; c++) if (pl[c] === FILLED) fillCount[c]!++;
    }
    const total = bestPlacements.length;
    const scored = bestPlacements.map((pl) => {
      let score = 0;
      for (let c = 0; c < len; c++) {
        score += pl[c] === FILLED ? fillCount[c]! : total - fillCount[c]!;
      }
      return { pl, score };
    });
    scored.sort((a, b) => b.score - a.score);
    for (const { pl: placement } of scored) {
      const next = grid.slice();
      // Seed the child propagation with the branched line plus the
      // crossing lines of exactly the cells this placement changes:
      // every other line is already at a fixed point for this grid.
      const seedRows: number[] = [];
      const seedCols: number[] = [];
      if (bestIsRow) seedRows.push(bestIdx);
      else seedCols.push(bestIdx);
      for (let c = 0; c < len; c++) {
        if (view[c] !== placement[c]) {
          if (bestIsRow) seedCols.push(c);
          else seedRows.push(c);
        }
        if (bestIsRow) next[bestIdx * W + c] = placement[c]!;
        else next[c * W + bestIdx] = placement[c]!;
      }
      const solved = search(p, next, { rows: seedRows, cols: seedCols }, depth + 1);
      if (solved) return solved;
      if (
        searchNodes >= NODE_BUDGET ||
        lineSolves >= TOTAL_LINE_BUDGET ||
        lineSolves - puzzleLineStart >= PER_PUZZLE_LINE_BUDGET
      ) {
        return null;
      }
    }
    return null;
  }

  // Too many placements to branch on whole lines: fall back to a single
  // cell of this line — its first unknown cell, filled first, then empty.
  let cell = -1;
  for (let c = 0; c < len; c++) {
    if (view[c] === UNKNOWN) {
      cell = c;
      break;
    }
  }
  if (cell < 0) return null;
  // Try the majority value first: when the line's placements were
  // enumerated (even past the branch cap), the value most of them give
  // this cell is the better first guess.
  let firstValue = FILLED;
  let secondValue = EMPTY;
  if (bestPlacements.length > 0) {
    let filled = 0;
    for (const pl of bestPlacements) if (pl[cell] === FILLED) filled++;
    if (filled * 2 < bestPlacements.length) {
      firstValue = EMPTY;
      secondValue = FILLED;
    }
  }
  for (const value of [firstValue, secondValue]) {
    const next = grid.slice();
    let solved: Int8Array | null;
    if (bestIsRow) {
      next[bestIdx * W + cell] = value;
      solved = search(p, next, { rows: [bestIdx], cols: [cell] }, depth + 1);
    } else {
      next[cell * W + bestIdx] = value;
      solved = search(p, next, { rows: [cell], cols: [bestIdx] }, depth + 1);
    }
    if (solved) return solved;
    if (
      searchNodes >= NODE_BUDGET ||
      lineSolves >= TOTAL_LINE_BUDGET ||
      lineSolves - puzzleLineStart >= PER_PUZZLE_LINE_BUDGET
    ) {
      return null;
    }
  }
  return null;
}

// Verify a finished grid against every clue.
function verify(p: Puzzle, grid: Int8Array): boolean {
  const clueOf = (cells: number[]): number[] => {
    const out: number[] = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a: number[], b: number[]): boolean =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < p.height; y++) {
    const row: number[] = [];
    for (let x = 0; x < p.width; x++) row.push(grid[y * p.width + x]!);
    if (!same(clueOf(row), p.rows[y]!)) return false;
  }
  for (let x = 0; x < p.width; x++) {
    const col: number[] = [];
    for (let y = 0; y < p.height; y++) col.push(grid[y * p.width + x]!);
    if (!same(clueOf(col), p.cols[x]!)) return false;
  }
  return true;
}

function solveOne(p: Puzzle): Int8Array {
  puzzleLineStart = lineSolves;
  searchNodes = 0;
  const grid = new Int8Array(p.width * p.height);
  const first = propagate(p, grid);
  if (first === 'solved' && verify(p, grid)) return grid;
  if (first !== 'contradiction') {
    if (probeRoot(p, grid) && verify(p, grid)) return grid;
    const solved = search(p, grid);
    if (solved && verify(p, solved)) return solved;
  }
  // Unsolved (or budget spent): answer with the propagated partial grid,
  // unknown cells empty — still a valid answer in the stated format.
  const partial = new Int8Array(p.width * p.height);
  propagate(p, partial);
  return partial;
}

function gridText(p: Puzzle, grid: Int8Array): string {
  const out: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solveOne(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
