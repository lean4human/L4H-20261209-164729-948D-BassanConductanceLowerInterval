import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Finset
open scoped BigOperators

/-- The sum of the degrees of the vertices in `S`. -/
def bassanConductanceVolume {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ∑ v ∈ S, G.degree v

/-- Each crossing edge is counted once, with its first endpoint in `S`. -/
def bassanConductanceCrossing {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card

/-- The cut ratio, evaluated on nonempty proper vertex subsets in the target. -/
def bassanConductanceRatio {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) : ℚ :=
  (bassanConductanceCrossing G S : ℚ) /
    (min (bassanConductanceVolume G S) (bassanConductanceVolume G Sᶜ) : ℚ)

/-- The lower interval in Question 1.7 of arXiv:2612.13221v1. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ n → (∀ v, 0 < G.degree v) →
    ¬ ∃ S : Finset (Fin n),
      S.Nonempty ∧ Sᶜ.Nonempty ∧
      (∀ T : Finset (Fin n), T.Nonempty → Tᶜ.Nonempty →
        bassanConductanceRatio G S ≤ bassanConductanceRatio G T) ∧
      (2 / 3 : ℚ) < bassanConductanceRatio G S ∧
      bassanConductanceRatio G S < (5 / 7 : ℚ)
