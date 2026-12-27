module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip

/-! # The hyperbolic metric is locally bi-Lipschitz to the complex coordinate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace Modular

open UpperHalfPlane

lemma lipAt_coe (x : ℍ) : LipAt UpperHalfPlane.coe x := by
  obtain ⟨M,hM⟩ := exists_gt x.im
  have hM' := x.im_pos.trans hM
  refine ⟨⟨M * 2,by positivity⟩, ball x (1/4) ∩ {z | z.im < M},
    inter_mem (ball_mem_nhds _ (by norm_num)) (continuous_im.continuousAt (gt_mem_nhds hM)),
    LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_⟩
  have hd : dist z w < 1/2 := by
    linarith [mem_ball.mp hz.1, mem_ball.mp hw.1, dist_triangle_right z w x]
  apply (dist_coe_le z w).trans
  change _ ≤ M * 2 * _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg (le_of_lt hw.2) ?_ w.im_pos.le (by positivity)
  rw [sub_le_iff_le_add]
  apply (Real.exp_bound_div_one_sub_of_interval dist_nonneg (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith [dist_nonneg (x:=z) (y:=w)]


instance : GoodMetric ℍ := by
  apply goodMetric_of_cover
  intro x
  have hx : x ∈ chart.target := trivial
  refine ⟨chart,hx,lipAt_coe x,?_⟩
  obtain ⟨r,hr,hr'⟩ := exists_between x.im_pos
  have hs := chart.map_target hx
  refine ⟨⟨r⁻¹,by positivity⟩, chart.source ∩ chart ⁻¹' {z | r < z.im},
    inter_mem (chart.source_mem_nhds hs) (chart.continuousAt hs ?_),
    LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_⟩
  · rw [chart.right_inv hx]
    exact continuous_im.continuousAt (lt_mem_nhds hr')
  · apply (dist_le_dist_coe_div_sqrt ..).trans
    change dist (chart.symm _) (chart.symm _) / _ ≤ r⁻¹ * _
    rw [chart.left_inv hz.1, chart.left_inv hw.1, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left dist_nonneg hr (Real.le_sqrt_of_sq_le (by
      rw [sq]; exact mul_le_mul_of_nonneg (le_of_lt hz.2) (le_of_lt hw.2) hr.le (im_pos _).le))

end Modular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
