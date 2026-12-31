module

public import OAI.Geometry.PlaneColoring.BeamFilter

/-!
# One-sided circle tangent filters
-/

public section
noncomputable section

open Filter _root_.Topology NormedSpace
open scoped Real

namespace OAI.Geometry.PlaneColoring

private theorem circle_tangent (t : ℝ) :
    Tendsto (fun s => NormedSpace.normalize (slope ray t s)) (𝓝[≠] t)
      (𝓝 (ray (t+3/2))) := by
  let z := (π/3) • ray (t+3/2)
  have hp : 0 < π/3 := by positivity
  have ne : z ≠ 0 := smul_ne_zero hp.ne' (ray_ne_zero _)
  have hd : Tendsto (slope ray t) (𝓝[≠] t) (𝓝 z) :=
    (hasDerivAt_ray t).tendsto_slope
  have ht : Tendsto (fun s => NormedSpace.normalize (slope ray t s)) (𝓝[≠] t)
      (𝓝 (NormedSpace.normalize z)) :=
    (hd.norm.inv₀ (norm_ne_zero_iff.mpr ne)).smul hd
  rwa [normalize_smul_of_pos hp, normalize_eq_self_of_norm_eq_one (norm_ray _)] at ht

theorem circle_beam_gt (x : ℂ) (t : ℝ) :
    Tendsto (fun s => x + ray s) (𝓝[>] t) (beam (x+ray t) (t+3/2)) := by
  rw [tendsto_beam_iff]
  refine ⟨(continuous_const.add continuous_ray).continuousWithinAt, ?_⟩
  apply ((circle_tangent t).mono_left (nhdsGT_le_nhdsNE t)).congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  rw [slope_def_module, normalize_smul_of_pos (inv_pos.mpr (sub_pos.mpr hs)),
      add_sub_add_left_eq_sub]

theorem circle_beam_lt (x : ℂ) (t : ℝ) :
    Tendsto (fun s => x + ray s) (𝓝[<] t) (beam (x+ray t) (t-3/2)) := by
  rw [tendsto_beam_iff]
  refine ⟨(continuous_const.add continuous_ray).continuousWithinAt, ?_⟩
  rw [show t - 3/2 = t + 3/2 - 3 by ring, ray_sub_three]
  apply ((circle_tangent t).neg.mono_left (nhdsLT_le_nhdsNE t)).congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
  rw [slope_def_module, ← NormedSpace.normalize_neg, ← neg_smul, ← inv_neg, neg_sub,
      normalize_smul_of_pos (inv_pos.mpr (sub_pos.mpr hs)),
      add_sub_add_left_eq_sub]

end OAI.Geometry.PlaneColoring
