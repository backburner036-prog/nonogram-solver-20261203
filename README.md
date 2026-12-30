# Nonogram Solver

[![Licence: MIT](https://img.shields.io/badge/licence-MIT-blue.svg)](LICENSE)

[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/backburner036-prog/nonogram-solver-20261203/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/backburner036-prog/nonogram-solver-20261203/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver built for make.fun's
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202)
bounty ($150 in USDC). One program, `main.ts`, answers a whole set of
10 puzzles in a single run, deterministically, inside the 60-second wall
budget.

## How it works

- **Exact DP line solving** — for each row/column, forward/backward
  feasibility tables over the clue blocks find every cell all consistent
  placements agree on. Cells forced one way are fixed; a line with no
  legal placement is a contradiction.
- **Constraint propagation to a fixed point** — a worklist re-solves only
  the lines through a changed cell (seeded propagation), so a trial that
  sets one cell costs a small cascade instead of a full re-solve.
- **Probing with intersection** — every unknown cell is tried both ways;
  a value that contradicts proves the other value (adopting the surviving
  trial's whole grid), and when neither contradicts, every cell both
  trials agree on is fixed anyway.
- **Depth-first search** — branches on the whole-line placements of the
  most constrained line (fewest placements among the fewest-unknown
  candidates), tried in consensus order (closest to the majority of
  placements first), with a single-cell fallback when a line has too
  many placements. Work is budgeted in line solves and search nodes,
  never the wall clock, so two runs produce byte-identical output.

## Practice-set score

| | score |
|---|---|
| This solver | **600,000** (6/10 puzzles: i001–i006) |
| House baseline `line-guess 1.0.0` | 200,000 (2/10: i001, i003) |

Total wall time on the practice set: ~24 s (budget 60 s). Two runs
produce byte-identical `solution.txt` files (verified by sha256).

## Run

```sh
# Node 22+, no install needed (built-ins only)
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`): one line per row,
`#` filled, `.` empty.

## License

MIT — see [LICENSE](LICENSE).
