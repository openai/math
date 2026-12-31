module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Readout
import OAI.NumberTheory.Langlands.FinPlace.Row

/-!
# Dictionary lemmas for the width claims
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open _root_.NumberField

theorem rate_factor (F : GField) :
    Real.log (NumberField.rootDiscr F) =
      Real.log (↑|NumberField.discr F|) / Module.finrank ℚ F := by
  rw [NumberField.rootDiscr_def, Real.log_rpow, div_eq_mul_inv, mul_comm]
  exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)

/-- Sector shift works for any arithmetic Frobenius lift. -/
theorem Hub.cluster_lift (F : GField) (v : FinPlace F) (g σ : F.G)
    (hσ : IsArithFrobAt (𝓞 ℚ) σ v.asIdeal) (j : ℤ) :
    inertiaCluster F v (g * σ ^ j) =
      inertiaCluster F v (g * v.arFrob ℚ ^ j) := by
  have one : v.IsFrobPow σ 1 := by
    rw [v.isFrobPow_iff, zpow_neg, zpow_one]
    exact IsArithFrobAt.mul_inv_mem_inertia hσ (v.isArithFrobAt ℚ)
  have each (i : ℤ) : v.IsFrobPow (σ ^ i) i := by
    induction i using Int.induction_on with
    | zero => simp [v.isFrobPow_zero]
    | succ i ih =>
      rw [zpow_add, zpow_one]
      exact ih.mul one
    | pred i ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg σ 1, zpow_one]
      exact ih.mul one.inv

  have hrow : v.row ((σ^j)⁻¹) = v.row ((v.arFrob ℚ ^ j)⁻¹) := by
    rw [← zpow_neg, ← zpow_neg]
    exact each _
  ext k
  have aux (t : F.G) :
      k ∈ inertiaCluster F v (g * t) ↔ v.row t⁻¹ = v.row (k⁻¹ * g) := by
    rw [v.row_eq, mul_inv_rev, inv_inv, ← mul_assoc, ← mul_inv_rev g t]
    rfl
  rw [aux, aux, hrow]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
