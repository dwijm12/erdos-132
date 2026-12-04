module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Challenge: Erdős Problem 132, second question

Erdős and Pach asked (https://www.erdosproblems.com/132): let `A` be a set of `n` points in
the plane. Must there be two distances which occur at least once but between at most `n`
pairs of points? Must the number of such distances tend to infinity as `n → ∞`?

This file states a positive answer to the **second** question.

* `Erdos132.erdos_132.parts.ii` is the statement of the second question in pull request
  #4389 to google-deepmind/formal-conjectures (`FormalConjectures/ErdosProblems/132.lean`,
  where it is marked open). The three definitions are copied from there; the only change is
  that the notation `ℝ²` is written out as `EuclideanSpace ℝ (Fin 2)`, so that this file
  imports only Mathlib.
* `Erdos132.rare_distances_unbounded` says the same without the minimum: for every `K` there
  is `n₀` such that every set of at least `n₀` points has more than `K` such distances.
* `Erdos132.two_rare_distances_eventually` is the case `K = 1`: the first question has a
  positive answer for all sufficiently large `n`.

What is **not** claimed: the first question for every `n ≥ 5` (it remains open for small
`n`; the threshold `n₀` here is not explicit), and any rate of growth (Erdős suggested
`n ^ (1 - o(1))`).

Conventions. A distance is counted by unordered pairs: `distanceMultiplicity P d` is half the
number of ordered pairs of distinct points at distance `d`, and that number is even.
`lowMultiplicityDistances P` is contained in the finite set of distances of `P`, so its
`Set.ncard` is its number of elements. For every `n` there is a set of `n` points, so the
infimum in `minLowMultiplicityDistances n` is over a non-empty set of natural numbers.
-/

@[expose] public section

open Filter

namespace Erdos132

/-- The number of **unordered pairs** of distinct points of `P` at distance exactly `d`. -/
noncomputable def distanceMultiplicity (P : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : ℕ :=
  (P.offDiag.filter fun p => dist p.1 p.2 = d).card / 2

/-- The set of distances that occur in `P` at least once but between at most `|P|` pairs of
points. -/
noncomputable def lowMultiplicityDistances (P : Finset (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  {d | 0 < distanceMultiplicity P d ∧ distanceMultiplicity P d ≤ P.card}

/-- The minimum, over all configurations of `n` points in the plane, of the number of
distances that occur at least once but between at most `n` pairs of points. -/
noncomputable def minLowMultiplicityDistances (n : ℕ) : ℕ :=
  sInf {(lowMultiplicityDistances P).ncard |
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (_ : P.card = n)}

/-- **Erdős Problem 132, second question.** The number of distances that occur at least once
but between at most `n` pairs of points tends to infinity with `n`: the minimum of this number
over all sets of `n` points of the plane tends to infinity. -/
theorem erdos_132.parts.ii :
    Tendsto minLowMultiplicityDistances atTop atTop := by
  sorry

/-- The same statement with explicit quantifiers: for every `K` there is `n₀` such that every
set of at least `n₀` points of the plane has more than `K` distances that occur at least once
but between at most `n` pairs of points. -/
theorem rare_distances_unbounded : ∀ K : ℕ, ∃ n₀ : ℕ,
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n₀ ≤ P.card →
      K < (lowMultiplicityDistances P).ncard := by
  sorry

/-- The first question of Erdős Problem 132 for all sufficiently large sets: there is `n₀`
such that every set of at least `n₀` points of the plane has two distances that occur at
least once but between at most `n` pairs of points. -/
theorem two_rare_distances_eventually : ∃ n₀ : ℕ,
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n₀ ≤ P.card →
      2 ≤ (lowMultiplicityDistances P).ncard := by
  sorry

end Erdos132
