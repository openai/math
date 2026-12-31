module

public import OAI.NumberTheory.Langlands.AddCharacter.Conductor
public import OAI.NumberTheory.Langlands.OrdBall
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra

/-!
# Basic properties of the additive conductor
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped NNReal
open Set

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem mem_ordBall_iff_modulus {x : K} {n : ℤ} :
    x ∈ ordBall K n ↔ modulus K x ≤ (resCard K : ℝ≥0) ^ (-n) := by
  by_cases hx : x = 0
  · simp [hx]
  have hq : 1 < (resCard K : ℝ≥0) := by exact_mod_cast one_lt_resCard K
  rw [modulus_eq_zpow hx, zpow_le_zpow_iff_right₀ hq, neg_le_neg_iff, mem_ordBall_iff_ordInt hx]

namespace AddCharacter

variable {ψ φ : AddCharacter K} {n : ℤ}

private theorem cond_nonempty : {n : ℤ | ∀ x ∈ ordBall K (-n), ψ x = 1}.Nonempty := by
  have h := (IsLocallyConstant.iff_eventually_eq _).mp ψ.locallyConstant_ultra 0
  rw [ψ.map_zero] at h
  obtain ⟨n,-,hn⟩ := (nhds_basis_ordBall K).mem_iff.mp h
  exact ⟨-n, fun _ hx ↦ hn (by simpa using hx)⟩

private theorem cond_bdd (hψ : ψ ≠ 1) :
    BddAbove {n : ℤ | ∀ x ∈ ordBall K (-n), ψ x = 1} := by
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 1 := by
    by_contra! hall
    exact hψ (ext hall)
  obtain ⟨m,hm⟩ := exists_mem_ordBall x
  exact ⟨-m, fun n hn ↦ le_of_not_gt fun h ↦ hx
    (hn x (ordBall_antitone K (by omega : -n ≤ m) hm))⟩

theorem le_conductor (hψ : ψ ≠ 1) :
    n ≤ ψ.conductor ↔ ∀ x ∈ ordBall K (-n), ψ x = 1 := by
  have he : ψ.conductor = sSup {n : ℤ | ∀ x ∈ ordBall K (-n), ψ x = 1} := by
    simp [mem_ordBall_iff_modulus, conductor]
  rw [he]
  exact ⟨fun h x hx ↦ Int.csSup_mem cond_nonempty (cond_bdd hψ) x
    (ordBall_antitone K (neg_le_neg h) hx), fun h ↦ le_csSup (cond_bdd hψ) h⟩

theorem eq_one_of_mem_ordBall {x : K} (hx : x ∈ ordBall K (-ψ.conductor)) : ψ x = 1 := by
  by_cases hψ : ψ = 1
  · simp [hψ]
  · exact (le_conductor hψ).mp le_rfl x hx

theorem forall_ordBall (hψ : ψ ≠ 1) :
    (∀ x ∈ ordBall K n, ψ x = 1) ↔ -n ≤ ψ.conductor := by
  rw [le_conductor hψ, neg_neg]

/-- Annihilator of a ball. -/
theorem forall_ordBall_mul (hψ : ψ ≠ 1) (y : K) :
    (∀ x ∈ ordBall K n, ψ (x*y) = 1) ↔ y ∈ ordBall K (-ψ.conductor - n) := by
  by_cases hy : y = 0
  · simp [hy]
  have he := (ordBall_image_mul hy n)
  have h := forall_ordBall (n := ordInt y + n) hψ
  change (∀ x ∈ (ordBall K _ : Set K), _) ↔ _ at h
  rw [← he, forall_mem_image] at h
  simp_rw [mul_comm _ y]
  refine h.trans ?_
  rw [mem_ordBall_iff_ordInt hy]
  omega

theorem conductor_scale (hψ : ψ ≠ 1) (a : Kˣ) :
    (ψ.scale a).conductor = ψ.conductor + ordInt (a : K) := by
  have he (n) : n ≤ (ψ.scale a).conductor ↔ n ≤ ψ.conductor + ordInt (a : K) := by
    rw [le_conductor (mt (scale_unit_eq_one a).mp hψ)]
    simp_rw [scale_apply, mul_comm (a : K)]
    rw [forall_ordBall_mul hψ, mem_ordBall_iff_ordInt a.ne_zero]
    omega
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

@[simp] theorem conductor_inv : ψ⁻¹.conductor = ψ.conductor := by
  simp [conductor]

theorem min_le_conductor_mul (h : ψ * φ ≠ 1) :
    min ψ.conductor φ.conductor ≤ (ψ * φ).conductor := by
  rw [le_conductor h]
  intro x hx
  rw [mul_apply, eq_one_of_mem_ordBall (ordBall_antitone K (neg_le_neg (min_le_left ..)) hx),
    eq_one_of_mem_ordBall (ordBall_antitone K (neg_le_neg (min_le_right ..)) hx), mul_one]

theorem exists_conductor_eq (hψ : ψ ≠ 1) (n : ℤ) :
    ∃ ψ : AddCharacter K, ψ ≠ 1 ∧ ψ.conductor = n := by
  let a := uniformizer K ^ (n - ψ.conductor)
  refine ⟨ψ.scale a, mt (scale_unit_eq_one a).mp hψ, ?_⟩
  rw [conductor_scale hψ]
  simp [a, ordInt_zpow]

theorem exists_scale_of_conductor_eq (hψ : ψ ≠ 1) (hφ : φ ≠ 1)
    (h : ψ.conductor = φ.conductor) :
    ∃ a : Kˣ, ‖(a : K)‖ = 1 ∧ ψ.scale a = φ := by
  obtain ⟨a,rfl⟩ := scale_surjective_ultra hψ φ
  have ha : a ≠ 0 := by rintro rfl; exact hφ (scale_zero ψ)
  refine ⟨Units.mk0 a ha, ?_, rfl⟩
  have e := conductor_scale hψ (Units.mk0 a ha)
  rw [Units.val_mk0] at e
  rw [Units.val_mk0, ← ord_eq_zero, ← coe_ordInt ha, show ordInt a = 0 by omega]
  rfl

end AddCharacter
end OAI.NumberTheory.Langlands
