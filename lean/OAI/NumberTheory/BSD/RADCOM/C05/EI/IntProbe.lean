module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary

/-! Testing single-block forms on integral probes. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Energy Filter Topology

/-- Real families are limits of positive multiples of integer families. -/
theorem dense_pos_mul_int {I : Type*} (P : (I → ℝ) → Prop)
    (hc : IsClosed {x | P x}) (h : ∀ (t : ℝ), 0 < t →
      ∀ z : I → ℤ, P (t • (fun i ↦ (z i : ℝ)))) (x : I → ℝ) :
    P x := by
  let f (t : ℝ) := t⁻¹ • fun i ↦ (⌊t * x i⌋ : ℝ)
  refine hc.mem_of_tendsto (show Tendsto f atTop (𝓝 x) from ?_)
    ((eventually_gt_atTop 0).mono (fun t ht ↦ h _ (inv_pos.mpr ht) _))
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hlo : Tendsto (fun t : ℝ ↦ x i - t⁻¹) atTop (𝓝 (x i)) := by
    simpa using (tendsto_const_nhds (x := x i)).sub tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [show f t i = t⁻¹ * _ from rfl,
      le_inv_mul_iff₀ ht, mul_sub, mul_inv_cancel₀ ht.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (inv_mul_le_iff₀ ht).mpr (Int.floor_le _)

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Energy.Form

variable {β : Beta}

theorem le_iff_quad_int {g h : β.Form I} :
    g ≤ h ↔ ∀ x : I → ℤ, g.quad (fun i ↦ x i) ≤ h.quad (fun i ↦ x i) := by
  rw [le_iff_quad]
  refine ⟨fun h x ↦ h _, fun hx ↦ dense_pos_mul_int _ ?_ ?_⟩
  · have hc (f : β.Form I) : Continuous f.quad := by
      unfold quad
      simp_rw [bilin_eq, SymMat.ev_eq]
      fun_prop
    exact isClosed_le (hc _) (hc _)
  · intro t ht z
    simp only [quad, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx z) ht.le) ht.le

theorem ext_quad_int {g h : β.Form I}
    (he : ∀ x : I → ℤ, g.quad (fun i ↦ x i) = h.quad (fun i ↦ x i)) : g = h :=
  le_antisymm (le_iff_quad_int.mpr fun x ↦ (he x).le)
    (le_iff_quad_int.mpr fun x ↦ (he x).ge)

end Energy.Form

theorem Beta.sum_sq_single (β : Beta) :
    ∑ i : I, β.sq (Pi.single i 1) = 1 := by
  ext k i j
  simp [SymMat.mat_sq, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.one_apply]

end OAI.NumberTheory.BSD.RADCOM
