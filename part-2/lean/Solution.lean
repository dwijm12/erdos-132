module

public import RareDistances.Erdos132

/-!
# Solution

The proof is in `RareDistances/`. Its main theorem is
`RareDistances.rareDistancesDiverge` in `RareDistances/Main.lean`; the file
`RareDistances/Erdos132.lean` translates it into the three statements below. See `README.md`
for the architecture of the proof.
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
    Tendsto minLowMultiplicityDistances atTop atTop :=
  RareDistances.FC.tendsto_minLowMultiplicityDistances

/-- The same statement with explicit quantifiers: for every `K` there is `n₀` such that every
set of at least `n₀` points of the plane has more than `K` distances that occur at least once
but between at most `n` pairs of points. -/
theorem rare_distances_unbounded : ∀ K : ℕ, ∃ n₀ : ℕ,
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n₀ ≤ P.card →
      K < (lowMultiplicityDistances P).ncard :=
  RareDistances.FC.rare_distances_unbounded

/-- The first question of Erdős Problem 132 for all sufficiently large sets: there is `n₀`
such that every set of at least `n₀` points of the plane has two distances that occur at
least once but between at most `n` pairs of points. -/
theorem two_rare_distances_eventually : ∃ n₀ : ℕ,
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n₀ ≤ P.card →
      2 ≤ (lowMultiplicityDistances P).ncard :=
  RareDistances.FC.two_rare_distances_eventually

end Erdos132
