module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Geo

/-! # Transverse displacement along the axis -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {S F K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Field K]

open scoped RealInnerProductSpace

variable {a x y : S}

lemma hyp_lower (ha : ‖a‖ = 1) (hx : ⟪a,x⟫ = 0) (t : ℝ) :
    ‖t • a + x‖^2 = t^2 + ‖x‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_left, hx, norm_smul, ha]
  simp

lemma hyp (ha : ‖a‖ = 1) (hx : ⟪a,x⟫ = 0) {t : ℝ} (ht : 0 < t) :
    ‖t • a + x‖ ≤ t + ‖x‖^2/t := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  nlinarith [hyp_lower ha hx t]

lemma hyp_lim (ha : ‖a‖ = 1) (hx : ⟪a,x⟫ = 0) :
    Tendsto (fun t : ℝ ↦ ‖t • a + x‖ - t) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id (a := ‖x‖^2))
  · filter_upwards with t
    nlinarith [hyp_lower ha hx t, norm_nonneg (t • a + x)]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact sub_le_iff_le_add'.mpr (hyp ha hx ht)

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
