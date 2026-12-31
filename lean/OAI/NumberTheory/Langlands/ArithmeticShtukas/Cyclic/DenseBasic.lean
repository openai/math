module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Localization.Away.Basic

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open MvPolynomial


/-- Point separation on a principal open of affine space. -/
public lemma dense_open {ι : Type} {d : MvPolynomial ι ℂ} (hd : d ≠ 0)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra (MvPolynomial ι ℂ) R]
    [IsScalarTower ℂ (MvPolynomial ι ℂ) R] [IsLocalization.Away d R]
    {a b : R} (h : ∀ f : R →ₐ[ℂ] ℂ, f a = f b) :
    a = b := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj d (a - b)
  have hdp : d * p = 0 := by
    have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero, ← aeval_eq_eval]
    by_cases e : aeval x d = 0
    · rw [e, zero_mul]
    have u := isUnit_iff_ne_zero.mpr e
    let f : R →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom d u
    have ep : f (algebraMap _ _ p) = aeval x p := by
      unfold f
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rfl
    rw [← ep, ← hp, map_mul, map_sub, h f, sub_self, zero_mul, mul_zero]
  have ep := (mul_eq_zero.mp hdp).resolve_left hd
  have u := (IsLocalization.Away.algebraMap_isUnit (S := R) d).pow n
  exact sub_eq_zero.mp (u.mul_right_cancel (by rw [hp, ep, map_zero, zero_mul]))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
