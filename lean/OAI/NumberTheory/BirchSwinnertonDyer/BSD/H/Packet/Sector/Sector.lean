module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Lam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Request

@[expose] public section
noncomputable section

/-!
Elementary sector calculus in Gaussian coordinates.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
variable (s : Sector)

lemma measurableSet_region : MeasurableSet s.region := by
  unfold region
  simp only [_root_.Set.ofPred_and, _root_.Set.ofPred_forall]
  exact (measurableSet_lt measurable_const (horizontal s.axis).measurable).inter
    (MeasurableSet.biInter s.dirs.finite_toSet.countable
      (fun _ _ => measurableSet_le (by fun_prop) measurable_const))

def weight : Plane → ℝ := s.region.indicator (horizontal s.axis)

lemma weight_nonneg (q : Plane) : 0 ≤ s.weight q :=
  Set.indicator_nonneg (fun _ h => h.1.le) q

lemma integrable_weight : Integrable s.weight (stdGaussian Plane) :=
  (IsGaussian.integrable_dual _ _).indicator s.measurableSet_region

lemma share_eq : s.share =
    Real.sqrt (2 * Real.pi) * ∫ q, s.weight q ∂stdGaussian Plane := by
  rw [share,weight,integral_indicator s.measurableSet_region]

lemma share_nonneg : 0 ≤ s.share := by
  rw [s.share_eq]
  exact mul_nonneg (by positivity) (integral_nonneg s.weight_nonneg)

lemma share_mono {s t : Sector} (h : ∀ q ∈ s.region, q ∈ t.region ∧
    horizontal s.axis q ≤ horizontal t.axis q) : s.share ≤ t.share := by
  rw [s.share_eq,t.share_eq]
  refine mul_le_mul_of_nonneg_left
    (integral_mono s.integrable_weight t.integrable_weight (fun q => ?_)) (by positivity)
  rw [weight]
  by_cases hq : q ∈ s.region
  · rw [weight,Set.indicator_of_mem hq,Set.indicator_of_mem (h q hq).1]
    exact (h q hq).2
  · rw [Set.indicator_of_notMem hq]
    exact t.weight_nonneg q

lemma share_pos_region (h : 0 < s.share) : s.region.Nonempty := by
  by_contra! rem
  rw [share, rem] at h
  simp at h

lemma gaussian_ae_ne_zero {d : Base} (hd : d ≠ 0) :
    ∀ᵐ q ∂stdGaussian Plane, ⟪Base.plane d, q⟫ ≠ 0 := by
  let f : StrongDual ℝ Plane := innerSL ℝ (Base.plane d)
  have hf : 0 < ‖f‖ := by simpa [f] using hd
  have : NeZero (‖f‖ ^ 2).toNNReal := ⟨by positivity⟩
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change stdGaussian Plane (f ⁻¹' {0}) = 0
  rw [← Measure.map_apply f.measurable (measurableSet_singleton _),
    IsGaussian.map_eq_gaussianReal,variance_dual_stdGaussian]
  exact (nullSingletonClass_gaussianReal this.out).measure_singleton _

open scoped Classical in
def cut (d : Base) : Sector := ⟨s.axis,insert d s.dirs⟩

@[simp] lemma axis_cut (d : Base) : (s.cut d).axis = s.axis := rfl

@[simp] lemma mem_dirs_cut (d c : Base) : c ∈ (s.cut d).dirs ↔ c = d ∨ c ∈ s.dirs := by
  simp [cut]

lemma mem_cut {d : Base} {q : Plane} :
    q ∈ (s.cut d).region ↔ q ∈ s.region ∧ ⟪Base.plane d, q⟫ ≤ 0 := by
  simp [region]
  tauto

lemma share_cut_add {d : Base} (hd : d ≠ 0) :
    (s.cut d).share + (s.cut (-d)).share = s.share := by
  simp only [share_eq,← mul_add]
  congr 1
  rw [← integral_add (integrable_weight _) (integrable_weight _)]
  refine integral_congr_ae ?_
  filter_upwards [gaussian_ae_ne_zero hd] with q hq
  classical
  rcases hq.lt_or_gt with h|h <;>
    simp only [weight, Set.indicator, mem_cut, axis_cut, map_neg,
      inner_neg_left, neg_nonpos, h.le, h.not_ge] <;> simp

lemma mem_full {e : Axis} {q : Plane} :
    q ∈ (full e).region ↔ 0 < horizontal e q := by simp [region]

lemma mem_slab {e z : Axis} {l r : ℝ} {q : Plane} :
    q ∈ (slab e z l r).region ↔
      0 < horizontal e q ∧ horizontal z q / horizontal e q ∈ Set.Icc l r := by
  simp only [region, _root_.Set.mem_ofPred_eq, axis_slab, mem_dirs_slab]
  apply and_congr_right
  intro h
  rw [Set.mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
  simp only [forall_eq_or_imp, forall_eq, map_sub,map_smul, inner_sub_left,
    real_inner_smul_left, sub_nonpos, horizontal_apply]

open Set Topology

/-! ### Positive-band integral formula (also identifies full share) -/

private def error (q : Plane) := ∑ d ∈ s.dirs, ⟪Base.plane d,q⟫⁺

private def approx (n : ℕ) (q : Plane) := (horizontal s.axis q - n * error s q)⁺

private lemma err_nonneg (q : Plane) : 0 ≤ s.error q :=
  Finset.sum_nonneg fun _ _ => posPart_nonneg _

private lemma approx_cont (n : ℕ) : Continuous (s.approx n) := by
  unfold approx error
  fun_prop

private lemma approx_hom (n : ℕ) (c : ℝ) (q : Plane) (hc : 0 ≤ c) :
    s.approx n (c • q) = c * s.approx n q := by
  have hp (x) : (c*x)⁺ = c*x⁺ := by simp [posPart,mul_max_of_nonneg _ _ hc]
  simp only [approx, error, map_smul, real_inner_smul_right, hp, ← Finset.mul_sum,
    smul_eq_mul, mul_left_comm (n : ℝ) c, ← mul_sub]

private lemma approx_tendsto (q : Plane) :
    Tendsto (fun n => s.approx n q) atTop (𝓝 (s.weight q)) := by
  rcases (s.err_nonneg q).eq_or_lt with h | h
  · have h' : q ∈ s.region ↔ 0 < horizontal s.axis q := by
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => posPart_nonneg _)).mp h.symm
      simpa only [region, _root_.Set.mem_ofPred, and_iff_left_iff_imp]
        using (fun (_ : 0 < horizontal s.axis q) d hd => posPart_eq_zero.mp (this d hd))
    refine tendsto_const_nhds.congr (fun n => ?_)
    simp only [weight,approx,← h,mul_zero,sub_zero]
    rcases lt_or_ge 0 (horizontal s.axis q) with hq | hq
    · rw [indicator_of_mem (h'.mpr hq),posPart_eq_self.mpr hq.le]
    · rw [indicator_of_notMem (mt h'.mp hq.not_gt),posPart_eq_zero.mpr hq]
  · have h' : q ∉ s.region := fun hm => h.ne' (Finset.sum_eq_zero
      (fun d hd => posPart_eq_zero.mpr (hm.2 d hd)))
    rw [weight, indicator_of_notMem h']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const' h).eventually
      (eventually_ge_atTop (horizontal s.axis q))] with n hn
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr hn)).symm

private lemma approx_integral (μ : Measure Plane) (hi : Integrable (horizontal s.axis) μ) :
    Tendsto (fun n => ∫ q, s.approx n q ∂μ) atTop (𝓝 (∫ q, s.weight q ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence _
    (fun n => (s.approx_cont n).aestronglyMeasurable) hi.pos_part _
    (Eventually.of_forall s.approx_tendsto)
  intro n
  refine Eventually.of_forall (fun q => ?_)
  rw [approx,Real.norm_of_nonneg (posPart_nonneg _)]
  exact max_le_max (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (s.err_nonneg q))) le_rfl

lemma mp (e : Axis) : MeasurePreserving (horizontal e) Lam Lam := by
  have h : ‖Base.plane e.val‖ = 1 := (Base.plane.norm_map _).trans e.prop
  rw [show horizontal e = adj (rayIso h) by ext; rw [adj_rayIso,horizontal_apply]]
  exact mp_Lam _

lemma shell_share (I : Band) :
    ∫ q in {q | |horizontal s.axis q| ∈ Ioc I.a I.b}, s.weight q ∂Lam =
      I.len * s.share := by
  let v : Plane := Base.plane s.axis.val
  have hv : ‖v‖ = 1 := (Base.plane.norm_map _).trans s.axis.prop
  rw [share_eq, ← mul_assoc]
  refine tendsto_nhds_unique (s.approx_integral _ ?_)
    (((s.approx_integral _ (IsGaussian.integrable_dual _ _)).const_mul _).congr ?_)
  · refine ((shell_integrable (b := I.b) I.pos v).mono_set
      (fun q h => Ioc_subset_Icc_self h)).mono'
      (horizontal s.axis).continuous.aestronglyMeasurable (Eventually.of_forall (fun q => ?_))
    exact (norm_inner_le_norm v q).trans_eq (by rw [hv,one_mul])
  · intro n
    exact (shell_integral I.pos I.lt.le (e := v) (by intro h; simp [h] at hv)
      (s.approx_cont n) (s.approx_hom n)).symm

local instance : NullSingletonClass (Lam : Measure ℝ) := by rw [Lam_real]; infer_instance

lemma share_formula (I : Band) :
    ∫ q in s.region ∩ (horizontal s.axis ⁻¹' I.range), horizontal s.axis q ∂Lam =
      I.len * s.share := by
  rw [← shell_share]
  rw [weight,setIntegral_indicator s.measurableSet_region]
  have he : ∀ᵐ q ∂Lam, horizontal s.axis q ∈ I.range ↔ horizontal s.axis q ∈ Ioc I.a I.b :=
    (mp s.axis).quasiMeasurePreserving.ae
      (show ∀ᵐ x : ℝ ∂Lam, x ∈ I.range ↔ x ∈ Ioc I.a I.b from
        (show I.range =ᵐ[Lam] (Ioc I.a I.b) from Ioo_ae_eq_Ioc).mono (fun _ => Iff.of_eq))
  refine setIntegral_congr_set ?_
  filter_upwards [he] with q hq
  change (q ∈ s.region ∧ horizontal s.axis q ∈ I.range) =
    (|horizontal s.axis q| ∈ Ioc I.a I.b ∧ q ∈ s.region)
  apply propext
  rw [and_comm (b := q ∈ s.region), hq]
  exact and_congr_right fun h => by rw [abs_of_pos h.1]

lemma integral_lam_len (I : Band) : (∫ x in I.range, x ∂Lam) = I.len :=
  (setIntegral_congr_set Ioo_ae_eq_Ioc).trans I.lam_len

@[simp] lemma share_full (e : Axis) : (full e).share = 1 := by
  let I : Band := default
  have M := ((mp e).restrict_preimage (show MeasurableSet I.range from measurableSet_Ioo)).map_eq
  apply mul_left_cancel₀ I.len_pos.ne'
  rw [mul_one,← share_formula,axis_full,inter_eq_self_of_subset_right _,
    ← integral_lam_len,← M,
    integral_map (horizontal e).measurable.aemeasurable measurable_id'.aestronglyMeasurable]
  intro q hq
  exact mem_full.mpr (I.pos.trans hq.1)

lemma share_le_one : s.share ≤ 1 :=
  (share_mono (t := full s.axis) (fun _ h => ⟨mem_full.mpr h.1,le_rfl⟩)).trans_eq (share_full _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector
