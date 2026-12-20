module
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.Region.SplitProof
import OAI.NumberTheory.BSD.RADCOM.Region.RayProof
import OAI.NumberTheory.BSD.RADCOM.HMat.DetCalculus

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
open Filter Topology
open scoped Quaternion

theorem continuous_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C) : Continuous (I.capacity C) := by
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [show I.capacity C = _ from funext fun W => formula' h W hy hs]
  exact continuous_const.mul (continuous_detP.comp (pullL Y).continuous)

theorem lipschitz_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    {s : Set (HMat ι)} (hs : Bornology.IsBounded s) :
    ∃ K, LipschitzOnWith K (I.capacity C) s := by
  obtain ⟨Y, hy, hys⟩ := getT h
  rw [show I.capacity C = _ from funext fun W => formula' h W hy hys]
  have hl := (pullL Y).lipschitzWith
  obtain ⟨R, hR⟩ := (hl.isBounded_image hs).exists_norm_le
  have hm : Set.MapsTo (pullL Y) s (Set.Iic (R • 1)) := fun X hX =>
    (le_norm_smul_one _).trans (smul_le_smul_of_nonneg_right (hR _ ⟨X, hX, rfl⟩) posDef_one.nonneg)
  exact ⟨_, (ContinuousLinearMap.mul ℝ ℝ (factor I C Y)).lipschitzWith.comp_lipschitzOnWith
    ((lipschitzOnWith_detP _).comp hl.lipschitzOnWith hm)⟩

theorem capacity_growth {ι : Type} {I C : HMat ι} (h : I.IsCost C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (W : HMat ι),
      I.capacity C W ≤ K * ‖W‖ ^ (I.mat.rank - C.mat.rank) := by
  obtain ⟨Y, hy, hs⟩ := getT h
  let M := ‖pullL Y‖ + 1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨factor I C Y * M ^ (I.mat.rank - C.mat.rank),
    mul_pos (factor_pos h hy) (pow_pos hM _), fun W => ?_⟩
  have hb : ‖W.pull Y‖ ≤ M * ‖W‖ := ((pullL Y).le_opNorm W).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [formula' h W hy hs, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (factor_pos h hy).le
  apply (detP_mono (le_norm_smul_one _)).trans
  rw [detP_smul (norm_nonneg _), detP_one, mul_one, hy.card]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

theorem continuousAt_tinv {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    (hp : 0 < I.capacity C W) :
    ContinuousAt (I.tinv C) W := by
  obtain ⟨Y, hy, hs⟩ := getT h
  apply ContinuousAt.congr_of_eventuallyEq (f := fun X => (X.pull Y)⁻¹.push Y)
  · exact (pushL Y).continuous.continuousAt.comp
      ((hasFDerivAt_inv (((pos_iff' h hy hs).mp hp).isUnit)).continuousAt.comp
        (f := pullL Y) (x := W) (pullL Y).continuous.continuousAt)
  · filter_upwards [(continuous_capacity h).continuousAt.eventually (lt_mem_nhds hp)] with X hX
    exact tinv_tframe h hX hy hs

theorem hasDerivAt_capacity {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    {f : ℝ → HMat ι} {t : ℝ}
    (hp : 0 < I.capacity C (f t)) (hd : HasDerivAt f W t) :
    HasDerivAt (fun x => I.capacity C (f x))
      (I.capacity C (f t) * ((I.tinv C (f t)).mat * W.mat).tr) t := by
  obtain ⟨Y, hy, hs⟩ := getT h
  have hd' : HasDerivAt (fun x => (f x).pull Y) (W.pull Y) t :=
    (pullL Y).hasFDerivAt.comp_hasDerivAt t hd
  rw [← inner_eq_tr, tinv_tframe h hp hy hs, real_inner_comm, ← inner_pull, real_inner_comm,
    show I.capacity C = _ from funext fun X => formula' h X hy hs]
  simp only [mul_assoc]
  exact (ContinuousLinearMap.mul ℝ ℝ (factor I C Y)).hasFDerivAt.comp_hasDerivAt t
    (hd'.hmat_detP ((pos_iff' h hy hs).mp hp))

theorem hasDerivAt_tinv {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    {f : ℝ → HMat ι} {t : ℝ}
    (hp : 0 < I.capacity C (f t)) (hd : HasDerivAt f W t) :
    HasDerivAt (fun x => I.tinv C (f x))
      (-(W.pull (I.tinv C (f t)).mat)) t := by
  obtain ⟨Y, hy, hs⟩ := getT h
  have hd' : HasDerivAt (fun x => (f x).pull Y) (W.pull Y) t :=
    (pullL Y).hasFDerivAt.comp_hasDerivAt t hd
  rw [tinv_tframe h hp hy hs, mat_push, pull_mul, pull_mul, pull_adj, ← neg_push]
  apply ((pushL Y).hasFDerivAt.comp_hasDerivAt t
    (hd'.hmat_inv (((pos_iff' h hy hs).mp hp).isUnit))).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually
    ((continuous_capacity h).continuousAt.eventually (lt_mem_nhds hp))] with x hx
  exact tinv_tframe h hx hy hs

theorem capacity_pos_add_ref {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) :
    ∀ᶠ t : ℝ in atTop, 0 < I.capacity C (W + t • I) := by
  have ht : Tendsto (fun t : ℝ => t⁻¹ • W + I) atTop (𝓝 I) := by
    simpa only [zero_smul, zero_add] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const W).add_const I
  filter_upwards [eventually_gt_atTop 0, ht.eventually
    ((continuous_capacity h).continuousAt.eventually (lt_mem_nhds (capacity_self_pos h)))]
    with t ht hW
  rw [show W + t • I = t • (t⁻¹ • W + I) by rw [smul_add, smul_inv_smul₀ ht.ne'],
    capacity_smul h _ ht.le]
  exact mul_pos (pow_pos ht _) hW

theorem exists_rat_padding {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℚ, 0 < s ∧ 0 < I.capacity C (W + s • I) ∧
      I.capacity C (W + s • I) < I.capacity C W + ε := by
  let f := fun t : ℝ => I.capacity C (W + t • I)
  have hf : Continuous f :=
    (continuous_capacity h).comp (continuous_const.add (continuous_id.smul continuous_const))
  let b := I.capacity C W + ε
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 < s ∧ f s ∈ Set.Ioo 0 b := by
    obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and (capacity_pos_add_ref h W)).exists
    rcases lt_or_ge (f t) b with hlt | hge
    · exact ⟨t, ht, ht', hlt⟩
    · have h0 : f 0 < b := by simpa [f, b]
      obtain ⟨a, ha, ha'⟩ := exists_between h0
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo ht.le hf.continuousOn ⟨ha, ha'.trans_le hge⟩
      exact ⟨s, hs.1, (capacity_nonneg h _).trans_lt ha, ha'⟩
  have he' := (eventually_gt_nhds hs).and (hf.continuousAt.eventually (isOpen_Ioo.mem_nhds hs'))
  obtain ⟨_, ⟨ht, ht'⟩, q, rfl⟩ :=
    mem_closure_iff_nhds.mp (Rat.denseRange_cast s) _ he'
  refine ⟨q, by exact_mod_cast ht, ?_⟩
  simpa only [f, Rat.cast_smul_eq_qsmul] using ht'

end OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof

namespace OAI.NumberTheory.BSD.RADCOM.HMat

public theorem regionTheory : RegionTheory where
  exists_frame := @RegionProof.exists_frame
  exists_frame_in := @RegionProof.exists_frame_in
  exists_tframe := @RegionProof.exists_tframe
  exists_tframe_in := @RegionProof.exists_tframe_in
  isTFrame_zero := @RegionProof.isTFrame_zero
  hcat_frame := @RegionProof.hcat_frame
  exists_separator_in := @RegionProof.exists_separator_in
  exists_separated_tframe := @RegionProof.exists_separated_tframe
  exists_separated_tframe_in := @RegionProof.exists_separated_tframe_in
  sum_tframe := @RegionProof.sum_tframe
  tframe_span := @RegionProof.tframe_span
  tle_iff := @RegionProof.tle_iff
  teq_iff := @RegionProof.teq_iff
  strict_iff_quad := @RegionProof.strict_iff_quad
  strict_iff_posDef := @RegionProof.strict_iff_posDef
  tstrict_iff_quad := @RegionProof.tstrict_iff_quad
  tstrict_iff_posDef := @RegionProof.tstrict_iff_posDef
  tstrict_mono := @RegionProof.tstrict_mono
  tstrict_mono_cost := @RegionProof.tstrict_mono_cost
  eventually_le_padding := @RegionProof.eventually_le_padding
  relDelta_nonneg := @RegionProof.relDelta_nonneg
  relDelta_self := @RegionProof.relDelta_self
  relDelta_pos := @RegionProof.relDelta_pos
  relDelta_frame := @RegionProof.relDelta_frame
  relDelta_frame_supported := @RegionProof.relDelta_frame_supported
  tendsto_capacity := @RegionProof.tendsto_capacity
  capacity_zero_cost := @RegionProof.capacity_zero_cost
  capacity_frame := @RegionProof.capacity_frame
  capacity_frame_supported := @RegionProof.capacity_frame_supported
  capacity_tframe := @RegionProof.capacity_tframe
  capacity_tframe_supported := @RegionProof.capacity_tframe_supported
  capacity_nonneg := @RegionProof.capacity_nonneg
  capacity_pos := @RegionProof.capacity_pos
  capacity_pos_of_tstrict := @RegionProof.capacity_pos_of_tstrict
  capacity_self_pos := @RegionProof.capacity_self_pos
  capacity_eq_zero := @RegionProof.capacity_eq_zero
  capacity_eq_zero_of_quad := @RegionProof.capacity_eq_zero_of_quad
  capacity_tcompress := @RegionProof.capacity_tcompress
  capacity_mono := @RegionProof.capacity_mono
  capacity_mono_tle := @RegionProof.capacity_mono_tle
  capacity_congr := @RegionProof.capacity_congr
  capacity_smul := @RegionProof.capacity_smul
  capacity_smul_cost := @RegionProof.capacity_smul_cost
  capacity_change_ref := @RegionProof.capacity_change_ref
  capacity_change_cost := @RegionProof.capacity_change_cost
  capacity_pull := @RegionProof.capacity_pull
  tinv_tframe := @RegionProof.tinv_tframe
  pull_tinv_tframe := @RegionProof.pull_tinv_tframe
  tinv_nonneg := @RegionProof.tinv_nonneg
  tinv_mul := @RegionProof.tinv_mul
  tinv_mul_apply := @RegionProof.tinv_mul_apply
  tinv_equation := @RegionProof.tinv_equation
  tinv_quad_pos := @RegionProof.tinv_quad_pos
  tinv_resolvent := @RegionProof.tinv_resolvent
  tinv_antitone := @RegionProof.tinv_antitone
  pull_tinv_pull := @RegionProof.pull_tinv_pull
  continuous_capacity := @RegionProof.continuous_capacity
  lipschitz_capacity := @RegionProof.lipschitz_capacity
  capacity_growth := @RegionProof.capacity_growth
  continuousAt_tinv := @RegionProof.continuousAt_tinv
  hasDerivAt_capacity := @RegionProof.hasDerivAt_capacity
  hasDerivAt_tinv := @RegionProof.hasDerivAt_tinv
  capacity_pos_add_ref := @RegionProof.capacity_pos_add_ref
  exists_rat_padding := @RegionProof.exists_rat_padding
  capacity_sum := @RegionProof.capacity_sum
  tstrict_sum := @RegionProof.tstrict_sum
  capacity_schur := @RegionProof.capacity_schur
  tstrict_schur := @RegionProof.tstrict_schur
  pull_tinv_schur := @RegionProof.pull_tinv_schur
  pull_tinv_sum := @RegionProof.pull_tinv_sum
  tinv_sum_orthogonal := @RegionProof.tinv_sum_orthogonal
  capacity_point := @RegionProof.capacity_point
  tinv_point := @RegionProof.tinv_point
  teq_point := @RegionProof.teq_point
  exists_curve_col := @RegionProof.exists_curve_col
  exists_curve_col_in := @RegionProof.exists_curve_col_in
  tframe_curve := @RegionProof.tframe_curve
  capacity_curve := @RegionProof.capacity_curve
  capacity_curve_supported := @RegionProof.capacity_curve_supported
  tinv_curve := @RegionProof.tinv_curve
  pull_tinv_curve := @RegionProof.pull_tinv_curve
  tle_curve := @RegionProof.tle_curve
  quad_pos_curve := @RegionProof.quad_pos_curve
  tendsto_capacity_add_cost := @RegionProof.tendsto_capacity_add_cost
  capacity_add_smul_cost := @RegionProof.capacity_add_smul_cost
  capacity_pos_add_cost := @RegionProof.capacity_pos_add_cost
  capacity_pos_mono_cost := @RegionProof.capacity_pos_mono_cost
  capacity_critical := @RegionProof.capacity_critical
  capacity_completion := @RegionProof.capacity_completion
  isCost_tcompress := @RegionProof.isCost_tcompress
  rank_tcompress := @RegionProof.rank_tcompress
  capacity_ray_const := @RegionProof.capacity_ray_const
  capacity_add_ray_cost := @RegionProof.capacity_add_ray_cost
  capacity_slope := @RegionProof.capacity_slope
  capacity_ray := @RegionProof.capacity_ray
  capacity_ray_of_pos := @RegionProof.capacity_ray_of_pos
  capacity_ray_smul := @RegionProof.capacity_ray_smul
  capacity_ray_cut := @RegionProof.capacity_ray_cut
  capacity_curve_ray_cost := @RegionProof.capacity_curve_ray_cost
  relDelta_diagId := @RegionProof.relDelta_diagId
  strict_diagId := @RegionProof.strict_diagId
  relDelta_one := @RegionProof.relDelta_one
  strict_one := @RegionProof.strict_one

end OAI.NumberTheory.BSD.RADCOM.HMat
