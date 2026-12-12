module

public import OAI.Analysis.HorizontalMatrixDisks

/-!
# Compact groups of graded unitary matrices

The Frobenius norm is invariant under unitary multiplication. The graded
unitaries form a closed subset of a sphere, so they are compact also as
a subset of the general linear group.
-/

@[expose] public noncomputable section

namespace OAI.Analysis

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

lemma frobenius_norm_eq_sqrt_trace (X : Matrix n n ℂ) :
    ‖X‖ = Real.sqrt (X * star X).trace.re := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [trace, Matrix.star_eq_conjTranspose, mul_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

lemma frobenius_norm_mul_of_unitary {U : Matrix n n ℂ} (hu : star U * U = 1) (X : Matrix n n ℂ) :
    ‖X * U‖ = ‖X‖ := by
  rw [frobenius_norm_eq_sqrt_trace, frobenius_norm_eq_sqrt_trace, star_mul, mul_assoc, ← mul_assoc U, mul_eq_one_comm.mp hu, one_mul]

lemma frobenius_norm_unitary_mul {U : Matrix n n ℂ} (hu : star U * U = 1) (X : Matrix n n ℂ) :
    ‖U * X‖ = ‖X‖ := by
  rw [← norm_star, star_mul, frobenius_norm_mul_of_unitary (by rw [star_star]; exact mul_eq_one_comm.mp hu), norm_star]

lemma isCompact_gradedUnitary (d : n → ℕ) : IsCompact {g | IsGradedUnitary d g} := by
  apply Units.isOpenEmbedding_val.isEmbedding.isCompact_iff.mpr
  have e : Units.val '' {g | IsGradedUnitary d g} =
      {U | HasDegreeShift d 0 U} ∩ {U | star U * U = 1} := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (Set.Subset.refl _)) ?_
    rintro U ⟨s, hu⟩
    exact ⟨⟨U, star U, mul_eq_one_comm.mp hu, hu⟩, ⟨s, hu⟩, rfl⟩
  rw [e]
  have c : IsClosed {U | HasDegreeShift d 0 U} := by
    simp only [HasDegreeShift, NumberTheory.Transcendence.ShiftHomog, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_closedBall 0 ‖(1 : Matrix n n ℂ)‖).of_isClosed_subset
    (c.inter (isClosed_eq (by fun_prop) continuous_const)) ?_
  rintro U ⟨_, hu⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa using (frobenius_norm_mul_of_unitary hu 1).le

end OAI.Analysis
