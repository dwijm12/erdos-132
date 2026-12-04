# Erdős Problem 132

Work on [Erdős Problem 132](https://www.erdosproblems.com/132), a question of Erdős and Pach about distances that occur rarely in a finite set of points of the plane:

> Let `A` be a set of `n` points in the plane. Must there be two distances which occur at least once but between at most `n` pairs of points? Must the number of such distances tend to infinity as `n → ∞`?

## Contents

- [`part-2/lean/`](part-2/lean/): a Lean 4 / Mathlib proof that the answer to the second question is yes. For every `K` there is `n₀` such that every set of at least `n₀` points of the plane has more than `K` distances that occur at least once but between at most `n` pairs. The statement is `erdos_132.parts.ii` from pull request #4389 to google-deepmind/formal-conjectures. See [`part-2/lean/README.md`](part-2/lean/README.md) for the statements, an outline of the proof, what is not proved, and who did what.

The first question is proved there only for all sufficiently large `n`, with no explicit threshold; it remains open for small `n`.

## Status

The Lean proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The proof was produced mostly by AI systems steered by the author, and no human mathematician has reviewed it; details are in [`part-2/lean/README.md`](part-2/lean/README.md) and [`part-2/lean/formalization.yaml`](part-2/lean/formalization.yaml).

## Licence

Apache-2.0; see [`LICENSE`](LICENSE).
