# Erdős Problem 132, second question: the number of rare distances tends to infinity

A Lean 4 / Mathlib proof that the second question of [Erdős Problem 132](https://www.erdosproblems.com/132) has a positive answer.

> Let `A` be a set of `n` points in the plane. Must there be two distances which occur at least once but between at most `n` pairs of points? Must the number of such distances tend to infinity as `n → ∞`? (Erdős and Pach)

Call a distance *rare* if it occurs at least once but between at most `n` unordered pairs of points of `A`. The theorem proved here: for every `K` there is `n₀` such that every set of at least `n₀` points of the plane has more than `K` rare distances.

## The statements

[`Challenge.lean`](Challenge.lean) states three theorems, and imports only Mathlib.

```lean
theorem erdos_132.parts.ii : Tendsto minLowMultiplicityDistances atTop atTop

theorem rare_distances_unbounded : ∀ K : ℕ, ∃ n₀ : ℕ,
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n₀ ≤ P.card → K < (lowMultiplicityDistances P).ncard

theorem two_rare_distances_eventually : ∃ n₀ : ℕ,
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n₀ ≤ P.card → 2 ≤ (lowMultiplicityDistances P).ncard
```

- `erdos_132.parts.ii` is the statement of the second question in [pull request #4389](https://github.com/google-deepmind/formal-conjectures/pull/4389) to google-deepmind/formal-conjectures (`FormalConjectures/ErdosProblems/132.lean`), where it is marked open. The definitions `distanceMultiplicity`, `lowMultiplicityDistances` and `minLowMultiplicityDistances` are copied from that file; the only change is that the notation `ℝ²` is written out as `EuclideanSpace ℝ (Fin 2)`.
- `rare_distances_unbounded` is the same statement without the minimum over configurations.
- `two_rare_distances_eventually` is its case `K = 1`: the first question has a positive answer for all sufficiently large `n`.

[`Solution.lean`](Solution.lean) proves them from `RareDistances.rareDistancesDiverge` (`RareDistances/Main.lean`) through `RareDistances/Erdos132.lean`. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry` outside the deliberate ones in `Challenge.lean`.

## What is not proved

- **The first question for every `n ≥ 5`.** It is proved only for `n ≥ n₀`, and `n₀` is not explicit: the proof is by contradiction, through a pigeonhole over an unbounded family of bands of convex layers, and gives no bound on `n₀(K)`. The first question remains open for small `n`.
- **Any rate of growth.** Erdős suggested that there may be `n^(1 − o(1))` rare distances. Nothing quantitative is proved here.

## Status of the problem and related work

As of 4 December 2026, erdosproblems.com lists Problem 132 as open, with a $100 prize for "any nontrivial result". Known results on the first question: Hopf and Pannwitz (1934) proved that the largest distance occurs at most `n` times; Erdős and Fishburn (1995) proved the first question for `n = 5, 6`; Clemen, Dumitrescu and Liu (2025) proved it for sets in convex position and for sets that are "not too convex". The problem page lists two proof claims, both partial and both on the first question or a related extremal question, and its discussion thread has notes on the cases `7 ≤ n ≤ 13`. We found no claimed proof of the second question in general. For sets in strictly convex position, growth of the number of rare distances is stated in a research note by Plasma AI on erdosproblems.ai (linked in `formalization.yaml`).

We have not carried out a literature search beyond the problem page, its discussion thread and references, the Formal Conjectures pull request, and the Palomar registry. Novelty is claimed only relative to those.

Other Lean work on Problem 132, none of which proves the second question: the statement file of the Formal Conjectures pull request (no proofs); [tomasztarlowski/erdos-132-rare-distances](https://github.com/tomasztarlowski/erdos-132-rare-distances) (Palomar `PALOMAR-2026-11-22-000019`: Hopf–Pannwitz, `n = 4, 5, 6`, a conditional reduction for `n = 14`); [g8r-b8/erdos132-lean](https://github.com/g8r-b8/erdos132-lean) (a bound for Problem 1.6 of Clemen–Dumitrescu–Liu); [EvanBeller/erdos-132](https://github.com/EvanBeller/erdos-132) (`n = 8`, conditional on literature).

## The proof

Fix `K`, and let `A` be a large set of `n` points with at most `K` rare distances; the aim is a contradiction. Every step below is about such a set (in Lean: "there is `n₀` such that for every `A` with `#A ≥ n₀` and `rareCount A ≤ K` …"). A distance that is not rare is *rich*: it occurs between more than `n` pairs.

Let `L₁` be the set of vertices of the convex hull of `A`, and `L_{i+1}` that of `A ∖ B_i`, where `B_i = L₁ ∪ … ∪ L_i`: these are the convex layers. For a distance `d`, the *2-core* is the largest set of points in which every point has at least two others at distance `d`. A *chain* is a sequence of points in strictly convex position whose consecutive difference vectors have directions in an interval of length `π/3`.

1. **Counting** (`two_mul_card_distSet_lt`, `card_le_two_mul_card_distSet_sq`). `A` has fewer than `n/2 + K` distinct distances, because each rich distance uses more than `n` of the `n(n − 1)/2` pairs. A set with `t` distinct distances has at most `2t² + 2` points: all but two of them lie on intersections of circles about those two.

2. **Layers** (`mem_outer_of_rank_lt`, `coreDeg_lt`, `card_pairsAt_le`, `outer_eq_chains`). Three facts about the `j` largest distances.
   - Each is realised only by pairs of points of `B_j`. A point `p` of a layer after the first is a convex combination of points of the previous layer, and one of them is farther from any given `q` than `p` is, since `|z − q|²` is strictly convex in `z`; iterating, a point of the `i`-th layer has `i − 1` larger distances from `q`.
   - The 2-core of such a distance `d` has maximum degree less than `8j`, so at most `(4j + 1)n` pairs are at distance `d`. The neighbours of `v` lie on a circle about `v`. If `z` is one of them and `w` a second neighbour of `z`, the neighbours of `v` on the far side of the line `vz` from `w` are farther than `d` from `w`; they lie on at most `j − 1` circles about `w`, each meeting the circle about `v` twice.
   - `B_j` is a union of at most `6j` chains. For a direction `μ`, the hull vertices with a supporting line whose outward normal is within `π/6` of `μ` form a chain when sorted by the projection orthogonal to `μ`, and six directions cover all normals.

3. **An incidence bound** (`ENRElem.enr`). Let `f` be strictly convex or strictly concave on a set, let `X, Y, U, V` be finite sets of reals, and let `T` be the number of `x ∈ X` with `f(x) ∈ Y`. Then `T · #U · #V ≤ 16 ((P · #U · #V)^(2/3) + P + #U · #V)`, where `P = #(X + U) · #(Y + V)`. Bounds of this kind go back to Elekes, Nathanson and Ruzsa. The proof is an ordering argument in the style of Ruzsa, Shakan, Solymosi and Szemerédi: along a strictly convex graph, consecutive difference vectors are pairwise distinct, and each translate of a pair of consecutive points is recovered from its first point and two small rank offsets in the grid `(X + U) × (Y + V)`.

4. **No heavy circle** (`no_heavy_circle`). For fixed `c > 0`, no circle contains `cn` points of `A`. Suppose a circle about `o` does. For a radius `ρ` let `A_ρ` be the set of points of `A` on the circle of radius `ρ` about `o`; the set of their polar angles has a small difference set, because a chord of given length subtends one of two angles and there are few distances. For a point `p`, the set `Λ(p, ρ)` of distances from `p` to `A_ρ` has at least `(#A_ρ − 1)/2` elements. Two such sets, for large `A_ρ` and `A_ρ'` and `{|p − o|, ρ} ≠ {|p' − o|, ρ'}`, share at most `δn` distances: a common distance gives angles with `cos y = C + B cos x`, the function `y(x)` is strictly convex or concave on each of two intervals, and step 3 applies with the angle sets. As there are fewer than `n/2 + K` distances, this forces all points other than `o` onto one circle about `o`, and then about `n/2` distances are rare.

5. **Rich rotations give a heavy circle** (`rich_rotations_circle`). Let `P` be a set of `m` points such that every vector `v ≠ 0` equals `q − p` for at most two pairs of points of `P`. If at least `c₁m` direct isometries each map at least `c₂m` points of `P` into `P`, then some circle contains at least `c₃m` points of `P`. By the Cauchy–Schwarz inequality there are two of the isometries `g ≠ g'` and `≫ m` others `h` such that `k = g'⁻¹g` maps `≫ m` points of the domain of `h` into it. As `k` maps three points of `P` into `P`, it is a rotation, with centre `w` say. The conjugate `hkh⁻¹` is the rotation by the same angle about `hw` and maps `≫ m` points of `P` into `P`; two such conjugates defined on three common points differ by a translation mapping three points of `P` into `P`, so they are equal. Hence `≫ m` of the `h` send `w` to one point `w'`, each maps `≫ m` points `y` of `P` to points at distance `|y − w|` from `w'`, and some circle about `w'` contains `≫ m` points. For arbitrary finite sets, a theorem of Mansfield and Passant (Combinatorica 44 (2024), Theorem 1.6) gives a heavy circle or large additive energy.

6. **Sparse anchors** (`sparse_anchors`). For fixed `c > 0` and `B`, there is no chain of `m ≥ cn` points of `A`, each at one distance `s` from some point of `A`, in which every sub-chain of length at most `s` has at most `B` points. Suppose there is, and fix for each chain point `x` a point `y_x` at distance `s`. Along a chain the distance from `x` grows by at least half the length traversed, so at most `4B + 1` chain points have their distance from `x` in a given interval of length `s`. Discard the pairs `(x, z)` of chain points whose distance lies in or next to an interval containing many distances of `A`. The remaining pairs have `O(m)` types `(|z − x|, |z − y_x|, side of the line x y_x)`, so `≫ m³` pairs of pairs have the same type, and for each of them the direct isometry taking `(x, y_x)` to `(x', y_x')` takes `z` to `z'`. Hence `≫ m` direct isometries each map `≫ m` chain points into the chain. A chain is in strictly convex position, so the hypothesis of step 5 holds (`card_pairs_le_two`), and step 5 gives a circle with `≫ m` points, against step 4.

7. **Surplus** (`surplus_rest`, `surplus_core`). At least `(α − ε)n` points lie outside `B_j`, where `α = 1/(6(K + 1)² + 6)`; hence, for a rich distance among the `j` largest, the 2-core has at least `(α − ε)n` more pairs than points. Let `δ` be the smallest rich distance. At most `K + 1` distances are at most `δ`, so by step 1 a set of diameter at most `δ` has at most `N₀ = 2(K + 1)² + 2` points, and every point is at distance `δ` from at most `6N₀` points. If many pairs at distance `δ` met `B_j`, then by step 2 many points of `B_j` at distance `δ` from some point would form a chain whose sub-chains of length at most `δ` have at most `N₀` points, against step 6. So almost all of the more than `n` pairs at distance `δ` lie within `A ∖ B_j`, which therefore has at least `(n − o(n))/(3N₀)` points. For the second statement, a rich distance among the `j` largest has more than `n` pairs, all within `B_j`, and passing to the 2-core does not decrease pairs minus points.

8. **Configurations of three and five points** (`classes35`). Configurations of three distinct points `p₀, p₁, p₂` and five points `q₁, …, q₅`, no three of the `q`'s collinear, whose fifteen distances `|pᵢ − q_k|` lie in a finite set `Λ`, form at most `42 · #Λ¹⁵` classes under direct isometries. Fix the distances. If the `p`'s are not collinear, the distances determine five points of the plane, no three collinear, which lie on the graph of a quadratic polynomial determined by the Gram matrix of `(p₁ − p₀, p₂ − p₀)`. Five such points lie on exactly one conic, so the inverse Gram matrices of all configurations with these distances lie on a line, on which they are roots of a non-zero polynomial of degree at most five (`K35Gram.gram_finite`); this gives at most ten configurations. If the `p`'s are collinear, the distances determine them and each `q_k` up to reflection in their line, which gives at most `32`.

9. **Deep vertices** (`deep_vertices`, with `separation`). For each of the `j` largest distances `d`, at most `εn` points of the 2-core lie outside `B₂` and have more than `36` neighbours in it. Suppose `εn` points `p` do. By Carathéodory's theorem applied twice there are nine pairs `(w₂, w₁)` of points of `A` such that every neighbour `q` of `p` has `|p − q| < |w₂ − q| < |w₁ − q|` for one of them, so five of the `37` neighbours share a pair. They lie on a circle about `p`, so with `p, w₂, w₁` they form a configuration as in step 8, with all fifteen distances among the `j` largest. By step 8 and the pigeonhole principle, `≫ n` of these configurations are images `g_p F` of one configuration `F` under direct isometries whose rotation angles lie in an interval of length `0.01`; let `x_p, y_p` be the images of two fixed `q`'s, at distance `ℓ` from each other. By step 2, after passing to `≫ n` of the points `p`, the distances from `p'` to `x_p` and `y_p` are less than `d` for all `p ≠ p'`. The separation lemma (if `x, y` are at distance `r` from `p`, and `g` is a non-trivial translation or a rotation by an angle at most `0.01` such that `|x − gp|`, `|gx − p|`, `|y − gp|`, `|gy − p|` are all less than `r`, then `|gx − x| ≥ 0.4|x − y|`) then gives `|x_p − x_p'| ≥ 0.4ℓ`. The points `x_p` lie in `B_j`, so by step 2 `≫ n` of them form a chain, whose sub-chains of length at most `ℓ` have at most three points, and each `x_p` is at distance `ℓ` from `y_p`. This contradicts step 6.

10. **Few layers** (`few_layers`). At most `(C₀ I² J^(2/3) + ε)n` pairs of points of `B_I` are at one of the `J` largest distances, for an absolute constant `C₀`. By step 4 each of these distances is at least half the diameter. Each of the first `I` layers is cut into boundedly many arcs: short runs of hull vertices with nearly the same supporting direction. If `p` has `J` points of its arc on either side and `|pq|` is one of the `J` largest distances, then `q` lies well inside the layer, since otherwise the distance from `q` would increase along the `J` points on one side of `p`. So, apart from few pairs, the pairs in question join two arcs that face each other and together form a convex polygon. Cut both arcs into blocks of `2J` consecutive points and call a pair of blocks a cell. By a fact of Morić and Pritchard (`MoricAux.moricPritchard`, proved here by induction from their Fact 3.2) two of the largest distances of a convex polygon cannot have a full block between their ends on both sides, so there are at most `2(rows + columns)` cells containing a pair. A cell is bad if three points of one block are joined to the same five points of the other. By step 8 a bad cell has two points of a block at one of boundedly many distances from each other, and step 6 with `B = 1` shows that few blocks do. Every other cell has `O(J^(5/3))` pairs by a Kővári–Sós–Turán bound (`FewAux.kst3`).

11. **Conclusion** (`rareDistancesDiverge_complex`). Take `2 ≤ I < J` such that the band `B_J ∖ B_I` has few points; this is possible because `M` disjoint bands cannot all have more than `n/M` points. At least `J − K` of the `J` largest distances are rich. For each of them, by steps 2, 7 and 9, all but a small number of the pairs of its 2-core lie within `B_I`, so at least `αn/2` pairs within `B_I` are at that distance. Summing gives `(J − K)αn/2` pairs, which exceeds the bound of step 10 when `J` is large compared with `I`.

The plane is modelled by `ℂ`, and the theorem is transferred to `EuclideanSpace ℝ (Fin 2)` along an isometry (`rareDistancesDiverge`).

## Where each step is in Lean

The comments in the Lean files label the steps as lemmas; the second column gives those labels.

| Step | Label in the Lean comments | Statement in | Proof in |
|---|---|---|---|
| 1. Counting | inequality (1) | `Counting.lean` | same |
| 2. Layers | Lemma 4.1 | `Layers.lean`, `CoreDegree.lean`, `Chains.lean` | same, and `ChainCover.lean` |
| 3. Incidence bound | bound (2) | `ENRElem.lean` | `ENRElemComb`, `ENRElem` |
| 4. No heavy circle | Lemma 3.1 | `Circle.lean` | `CircleAuxConvex`, `CircleAuxAngle`, `CircleAuxCommon`, `CircleAuxMain` |
| 5. Rich rotations | | `RichRotations.lean` | `RichRotCount`, `RichRotGeom`, `RichRot` |
| 6. Sparse anchors | Lemma 3.2 | `Anchors.lean` | `AnchorsAux1` … `AnchorsAux6` |
| 7. Surplus | Lemma 4.2 | `Surplus.lean` | `SurplusAux.lean`, `Surplus.lean` |
| 8. Three and five points | Lemma 2.1 | `Classes.lean` | `K35GramPoly`, `K35GramConic`, `K35Gram`, `K35ClassesAux`, `K35Classes` |
| 9. Deep vertices | Lemmas 4.3 and 4.4 | `Separation.lean`, `Deep.lean` | `Separation.lean`, `DeepAuxComb`, `DeepAuxGeom`, `DeepAuxSep`, `DeepAuxMain` |
| 10. Few layers | Lemma 5.1 | `FewLayers.lean` | `FewAuxKST`, `FewAuxBasic`, `FewAuxStep1`, `FewAuxPoly`, `FewAuxBad`, `FewAuxPair`, `FewAuxArcs`, `FewAuxMain`, `MoricAux` |
| 11. Conclusion | Section 6, Theorem 1 | `Main.lean` | same |
| The statements of `Challenge.lean` | | `Erdos132.lean` | same |

Other files: `Defs.lean` and `Plane.lean` (definitions), `Core.lean` (the 2-core), `ChainBasics.lean` and `ChainSelect.lean` (chains), `Unordered.lean` (unordered pairs).

## Conventions in the Lean statements

- **Direct isometries** are `z ↦ a * z + b` with `‖a‖ = 1`.
- **Ordered pairs.** `pairsAt A d` is the set of ordered pairs at distance `d`, so "at most `n` unordered pairs" reads `#(pairsAt A d) ≤ 2 * #A`; `Unordered.lean` proves the equivalence with unordered pairs.
- **No sorting of distances.** `rank A d` counts the distances larger than `d`, and `topSet A j` is the set of the `j` largest distances.
- **The 2-core** is defined as the union of all subsets in which every point has at least two neighbours at distance `d`. `Core.lean` proves that every vertex of the core has degree at least two in it, and that passing from any subset to the core does not decrease pairs minus points.
- **Explicit quantifiers.** There are no sequences and no `o(n)`, and the diameter is never normalised; `≫` and `o(n)` above stand for explicit constants and thresholds in the Lean statements.

## Who did what

**The mathematics.** The proof was produced mostly by AI systems (Claude Fable 5.2 in Claude Code and GPT Astra 6.2 in Codex), steered by the author. Steps 2, 4, 6 and 7 are adapted from three research notes by Plasma AI on erdosproblems.ai (linked in `formalization.yaml`).

**The formalization.** The Lean development was written by an AI coding agent (Claude Fable 5.2 in Claude Code), which also wrote `Challenge.lean`, `Solution.lean`, this README and `formalization.yaml`.

**Review.** No human mathematician has reviewed the proof or the Lean development. Lean checks the proofs. It does not check that `Challenge.lean` says what the problem asks; that file is short and is meant to be read.

## Checking it yourself

From this directory:

```bash
lake exe cache get
```

```bash
lake build
```

`lean-toolchain` pins Lean 4.35.0 and `lake-manifest.json` pins Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. `comparator.json` lists the three compared theorems. The workflow `.github/workflows/palomar-preflight.yml` at the repository root runs Palomar's mechanical verification (Comparator, Lean's kernel and the NanoDa kernel) on each commit.

## Licence

Apache-2.0; see [`LICENSE`](../../LICENSE) at the repository root.
