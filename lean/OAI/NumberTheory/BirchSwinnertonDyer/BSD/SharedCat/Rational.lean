module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.RingTheory.Localization.FractionRing

/-!
A preadditive category is ℚ-linear iff multiplication by any nonzero
natural number is invertible.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Preadditive C]

open scoped IsMulCommutative

@[instance_reducible] noncomputable def ratLinear
    (h : ∀ n : ℕ, n ≠ 0 → ∀ X : C, IsIso (n • 𝟙 X)) :
    Linear ℚ C := by
  have hn (n : ℕ) (h0 : n ≠ 0) : IsUnit (n : CatCenter C) := by
    have app (X : C) : IsIso ((n : CatCenter C).app X) := by
      rw [← nsmul_one]
      exact h n h0 X
    exact (isUnit_iff_isIso _).mpr (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ app)
  refine Linear.ofRingMorphism
    (IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom (CatCenter C)) ?_)
  rintro ⟨z, hz⟩
  have hz' := mem_nonZeroDivisors_iff_ne_zero.mp hz
  change IsUnit (z : CatCenter C)
  cases z with
  | ofNat n =>
    simpa using hn n (by rintro rfl; exact hz' rfl)
  | negSucc n =>
    simpa using (hn (n+1) (by omega)).neg

theorem isIso_nsmul_id [Linear ℚ C] (n : ℕ) (h : n ≠ 0) (X : C) :
    IsIso (n • 𝟙 X) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  have h' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
  exact ⟨⟨(n : ℚ)⁻¹ • 𝟙 X,
    by rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_inv_cancel₀ h', one_smul],
    by rw [Linear.smul_comp, Category.id_comp, smul_smul, inv_mul_cancel₀ h', one_smul]⟩⟩

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
