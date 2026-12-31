module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric

/-!
# Metric comparison for tube widths in the expanding chart

At equal chamber time, in the working region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Scan

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.Cyl
open scoped Topology _root_.ContDiff

theorem near_inner {a b : ℝ} (hb : 0 < b) (hb' : b ≤ 0.175) (ha : a < b) :
    ∃ δ > 0, ∀ ⦃x y : V 4⦄, b ≤ radF (sp x) → dist y x < δ → a < radF (sp y) := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_le_radF hb hb').exists_thickening_subset_open
    (isOpen_lt (f := fun _ => a) continuous_const continuous_radF)
    (fun _ hx => ha.trans_le hx)
  exact ⟨δ, hδ, fun x y hx hy =>
    h (Metric.mem_thickening_iff.mpr ⟨_, hx, (dist_sp_le y x).trans_lt hy⟩)⟩

private def slice := tx 0 '' {x | 0.126 ≤ radF x}

private theorem compact_slice : IsCompact slice :=
  (isCompact_le_radF (by norm_num) (by norm_num)).image (continuous_const.tx continuous_id)

private theorem scale (x : V 4) (t : ℝ) (hx : 0.126 ≤ radF (sp x)) (ht : x 0 = t) :
    ∃ z ∈ slice, x = z + tx t 0 := by
  refine ⟨tx 0 (sp x), ⟨_, hx, rfl⟩, ?_⟩
  rw [← tx_add, zero_add, add_zero, ← ht]
  simp

private theorem exp_le_rad_ofF {x : V 4} (hx : 0.126 ≤ radF (sp x)) :
    Real.exp (x 0) ≤ rad (ofF x) := by
  rw [← ofF_time hx]
  exact (le_abs_self _).trans ((norm_le_pi_norm _ _).trans (norm_le_rad _))

theorem compare_ofF : ∃ A B : ℝ, ∀ ⦃x y : V 4⦄, 0.126 ≤ radF (sp x) →
    0.126 ≤ radF (sp y) → y 0 = x 0 →
    dist (ofF y) (ofF x) ≤ A * dist y x * rad (ofF x) ∧
    dist y x * rad (ofF x) ≤ B * dist (ofF y) (ofF x) := by
  obtain ⟨A, hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact_slice
    (contDiff_ofF.of_le (by decide)).locallyLipschitz.locallyLipschitzOn
  have ht : LocallyLipschitzOn (ofF '' slice) toF := by
    rintro _ ⟨x, _, rfl⟩
    obtain ⟨K, t, ht, h⟩ :=
      ((contDiffAt_toF (ofF_mem x)).of_le (by decide)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨B, hB⟩ := ht.exists_lipschitzOnWith_of_compact
    (compact_slice.image contDiff_ofF.continuous)
  obtain ⟨C, hC⟩ := compact_slice.exists_bound_of_continuousOn
    (continuous_rad.comp contDiff_ofF.continuous).continuousOn
  refine ⟨A, B * C, ?_⟩
  intro x y hx hy he
  obtain ⟨u, hu, eu⟩ := scale x _ hx rfl
  obtain ⟨v, hv, ev⟩ := scale y _ hy he
  generalize ht' : x 0 = t at eu ev
  have hd : dist (ofF y) (ofF x) = dist (ofF v) (ofF u) * Real.exp t := by
    rw [eu, ev, ofF_shift, ofF_shift, dist_smul₀, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm]
  have hr : rad (ofF x) ≤ Real.exp t * C := by
    rw [eu, ofF_shift, rad_smul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC u hu)) (Real.exp_pos _).le
  rw [hd, show dist y x = dist v u from by rw [ev, eu, dist_add_right]]
  refine ⟨mul_le_mul (hA.dist_le_mul v hv u hu) (ht' ▸ exp_le_rad_ofF hx)
    (Real.exp_pos _).le (by positivity), ?_⟩
  have hb := hB.dist_le_mul _ ⟨v, hv, rfl⟩ _ ⟨u, hu, rfl⟩
  rw [toF_ofF, toF_ofF] at hb
  exact (mul_le_mul hb hr (rad_nonneg _) (by positivity)).trans_eq (by ac_rfl)

open scoped _root_.Matrix

open scoped Matrix.Norms.Elementwise in
private lemma hj : Continuous (jacmat ofF) := continuous_iff_continuousAt.mpr fun _ =>
  (contDiff_ofF.contDiffAt.jacmat (r := 0) (by decide)).continuousAt

open scoped Matrix.Norms.Operator in
theorem covector_size : ∃ A B : ℝ, ∀ ⦃x : V 4⦄, 0.126 ≤ radF (sp x) → ∀ ξ,
    let η := (jacmat ofF x)ᵀ *ᵥ ξ
    ‖η‖ ≤ A * (‖ξ‖ * rad (ofF x)) ∧ ‖ξ‖ * rad (ofF x) ≤ B * ‖η‖ := by
  let f (x : V 4) := (rad (ofF x))⁻¹ • (jacmat ofF x)ᵀ
  have hr x := rad_pos_iff.mpr (ofF_ne x)
  have hf : Continuous f :=
    ((continuous_rad.comp contDiff_ofF.continuous).inv₀ (fun x => (hr x).ne')).smul
      hj.matrix_transpose
  have hd x : (f x).det ≠ 0 := by
    rw [show f x = _ • _ from rfl, Matrix.det_smul, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hr x).ne')) (jac_place_det .f x)
  have hi : Continuous (fun x => (f x)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_matrix_inv (f x) ?_).comp hf.continuousAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hd x)
  obtain ⟨A, hA⟩ := compact_slice.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B, hB⟩ := compact_slice.exists_bound_of_continuousOn hi.continuousOn
  refine ⟨A, B, ?_⟩
  intro x hx ξ η
  obtain ⟨z, hz, ez⟩ := scale x _ hx rfl
  have ef : f x = f z := by
    have j : jacmat ofF (z + tx (x 0) 0) = Real.exp (x 0) • jacmat ofF z := by
      rw [ofF, jac_place_shift, Ch.sgn, one_mul]
    unfold f
    rw [ez, ofF_shift, rad_smul, abs_of_pos (Real.exp_pos _), j,
      Matrix.transpose_smul, mul_inv_rev, mul_smul, inv_smul_smul₀ (Real.exp_pos _).ne']
  let w := rad (ofF x) • ξ
  have hw : ‖ξ‖ * rad (ofF x) = ‖w‖ := by
    rw [show w = _ • _ from rfl, norm_smul, Real.norm_of_nonneg (hr _).le, mul_comm]
  have he : η = f z *ᵥ w := by
    unfold w
    rw [← ef, show f x = _ • _ from rfl, Matrix.smul_mulVec, Matrix.mulVec_smul,
      inv_smul_smul₀ (hr x).ne']
  rw [hw, he]
  constructor
  · exact (Matrix.linfty_opNorm_mulVec ..).trans
      (mul_le_mul_of_nonneg_right (hA z hz) (norm_nonneg _))
  · have h := Matrix.linfty_opNorm_mulVec (f z)⁻¹ (f z *ᵥ w)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd z)),
      Matrix.one_mulVec] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Scan
