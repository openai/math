module

public import OAI.Analysis.VectorCalculus.CoordinateDirections
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sobolev norm using ordered Cartesian derivatives

For smooth Euclidean functions one may take as the Sobolev H^k norm
the sum of the L² norms over all ordered Cartesian derivatives of
order at most k. The terms of top order include both orders of each
mixed second derivative when k = 2.
-/

namespace OAI.Analysis.Sobolev

@[expose] public noncomputable section

open MeasureTheory VectorCalculus
open scoped ENNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Includes the term with no derivatives, so this is inhomogeneous. -/
def orderedL2Norm (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → E) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (k + 1), ∑ is : Fin n → Fin d,
    eLpNorm' (iteratedPartialDeriv (List.ofFn is) f) 2 volume

/-- Order zero recovers the L² norm. -/
@[simp] theorem orderedL2Norm_zero (f : EuclideanSpace ℝ (Fin d) → E) :
    orderedL2Norm 0 f = eLpNorm' f 2 volume := by
  simp [orderedL2Norm, iteratedPartialDeriv]

theorem orderedL2Norm_mono (f : EuclideanSpace ℝ (Fin d) → E) {k l : ℕ} (h : k ≤ l) :
    orderedL2Norm k f ≤ orderedL2Norm l f :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))

theorem eLpNorm'_le_orderedL2Norm (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → E) :
    eLpNorm' f 2 volume ≤ orderedL2Norm k f := by
  simpa only [orderedL2Norm_zero] using orderedL2Norm_mono f (Nat.zero_le k)

end

end OAI.Analysis.Sobolev
