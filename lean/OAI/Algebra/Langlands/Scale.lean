module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Testing homogeneity by scaling -/

public section

namespace OAI.Algebra.Langlands

open MvPolynomial

variable {R σ : Type*} [CommSemiring R]

lemma coeff_aeval_scale (t : R) (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (aeval (fun i => C t * X i) f).coeff d =
      t ^ (Finsupp.weight (1 : σ → ℕ) d) * f.coeff d := by
  classical
  induction f using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [aeval_C, show algebraMap R (MvPolynomial σ R) a = C a from rfl,
      coeff_C]
    split
    · subst d; simp
    · rw [mul_zero]
  | add f g hf hg => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, mul_add]
  | mul_X f i h =>
    rw [map_mul, aeval_X, mul_left_comm, coeff_C_mul]
    by_cases hi : i ∈ d.support
    · have hle : Finsupp.single i 1 ≤ d :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      obtain ⟨d, rfl⟩ := exists_add_of_le hle
      rw [add_comm, coeff_mul_X, coeff_mul_X, h, map_add, Finsupp.weight_single,
        Pi.one_apply, one_smul, pow_succ', mul_assoc]
    · rw [coeff_mul_X', ite_eq_right hi, coeff_mul_X', ite_eq_right hi, mul_zero, mul_zero]

lemma aeval_scale_of_homogeneous (t : R) {f : MvPolynomial σ R} {m : ℕ}
    (hf : f.IsHomogeneous m) :
    aeval (fun i => C t * X i) f = C t ^ m * f := by
  ext d
  rw [coeff_aeval_scale, ← map_pow, coeff_C_mul]
  by_cases hd : f.coeff d = 0
  · rw [hd, mul_zero, mul_zero]
  · rw [hf hd]

lemma homogeneous_of_scale [IsCancelMulZero R] {t : R}
    (hi : Function.Injective (fun d : ℕ => t^d))
    {f : MvPolynomial σ R} {m : ℕ}
    (hf : aeval (fun i => C t * X i) f = C t ^ m * f) :
    f.IsHomogeneous m := by
  intro d hd
  apply hi
  have e := congrArg (AddMonoidAlgebra.coeff · d) hf
  rw [coeff_aeval_scale, ← map_pow, coeff_C_mul] at e
  exact mul_right_cancel₀ hd e

end OAI.Algebra.Langlands
