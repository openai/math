module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Ring.Ultra

/-! # Integer polynomials on ultrametric unit polydiscs -/

public section

namespace OAI.Analysis

open IsUltrametricDist MvPolynomial

/-- Evaluating an integer polynomial on the unit polydisc is bounded in norm by one
and preserves a common bound on the distance between corresponding coordinates. -/
theorem norm_aeval_le_one_and_norm_sub_aeval_le {ι R : Type*} [NormedCommRing R]
    [NormOneClass R] [Algebra ℤ R] [IsUltrametricDist R] (P : MvPolynomial ι ℤ) {x y : ι → R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, ‖x i - y i‖ ≤ d) :
    ‖aeval x P‖ ≤ 1 ∧ ‖aeval x P - aeval y P‖ ≤ d := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, sub_self, norm_zero, Subsingleton.elim (algebraMap ℤ R) (Int.castRingHom R)]
    exact ⟨norm_intCast_le_one .., hd⟩
  | add P Q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact ⟨(norm_add_le_max ..).trans (max_le hp.1 hq.1),
      (norm_add_le_max ..).trans (max_le hp.2 hq.2)⟩
  | mul_X P i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    refine ⟨(norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans hp.1), ?_⟩
    rw [← sub_add_sub_cancel _ (aeval x P * y i), ← mul_sub, ← sub_mul]
    refine (norm_add_le_max ..).trans (max_le ?_ ?_)
    · exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hp.1).trans (h i))
    · exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (hy i)).trans hp.2)

end OAI.Analysis
