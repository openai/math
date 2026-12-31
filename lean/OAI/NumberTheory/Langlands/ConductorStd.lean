module

public import OAI.NumberTheory.Langlands.AddCharacter.Conductor
public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.AbsoluteIndices
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Conductor of standard character equals the absolute different.
-/

public section

noncomputable section

open scoped NNReal

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem stdCharacter_dual (x : K) :
    (∀ y ∈ integers K, stdCharacter K (x * y) = 1) ↔
      ↑(-(absDiffExp K : ℤ)) ≤ ord K x := by
  let := resAlgebra K
  simp only [stdCharacter_eq_one_iff (resChar K).val]
  exact trace_dual_iff ℚ_[(resChar K).val] K x

theorem conductor_stdCharacter_scale {a : K} (ha : a ≠ 0) :
    ((stdCharacter K).scale a).conductor = (absDiffExp K : ℤ) + ordInt a := by
  unfold AddCharacter.conductor
  have hq : 1 < (resCard K : ℝ≥0) := by exact_mod_cast one_lt_resCard K
  apply IsGreatest.csSup_eq
  constructor
  · intro x hx
    rcases eq_or_ne x 0 with rfl | h
    · simp
    rw [modulus_eq_zpow h, zpow_le_zpow_iff_right₀ hq] at hx
    have hh : ↑(-(absDiffExp K : ℤ)) ≤ ord K (a * x) := by
      rw [AddValuation.map_mul, ← coe_ordInt ha, ← coe_ordInt h, ← WithTop.coe_add,
        WithTop.coe_le_coe]
      omega
    rw [AddCharacter.scale_apply, ← mul_one (a * x)]
    exact (stdCharacter_dual K _).mpr hh 1 (one_mem _)
  · intro n hn
    let x := (uniformizer K : K) ^ (-n)
    have hx : modulus K x = (resCard K : ℝ≥0)^n := by
      rw [map_zpow₀, modulus_uniformizer, zpow_neg, inv_zpow, inv_inv]
    have hd : ↑(-(absDiffExp K : ℤ)) ≤ ord K (a * x) := by
      refine (stdCharacter_dual K _).mp (fun y hy => ?_)
      rw [mul_assoc]
      apply hn (x * y)
      rw [map_mul, ← hx]
      apply mul_le_of_le_one_right zero_le
      rw [← NNReal.coe_le_coe, coe_modulus, NNReal.coe_one]
      exact pow_le_one₀ (norm_nonneg _) hy
    rw [AddValuation.map_mul, (isUnif_uniformizer K).ord_zpow, ← coe_ordInt ha,
      ← WithTop.coe_add, WithTop.coe_le_coe] at hd
    omega

theorem conductor_stdCharacter :
    (stdCharacter K).conductor = (absDiffExp K : ℤ) := by
  simpa using conductor_stdCharacter_scale K one_ne_zero

end OAI.NumberTheory.Langlands
