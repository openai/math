module

public import OAI.NumberTheory.Langlands.Bose.Energy
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
public import OAI.NumberTheory.Langlands.Bose.Edge
import OAI.NumberTheory.Langlands.Lipschitz
import OAI.NumberTheory.Langlands.Tensor.Gaussian
import OAI.Analysis.Langlands.Square.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Bridge formulas

Edge limits for both terms of the exact sensor price formula.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Bose

open Analysis.Langlands Probability.Langlands

open _root_.MeasureTheory Filter Topology Square

/-! ## Bands and integrability -/

variable {a b : ℝ} {f : ℂ → ℝ}

public lemma compact_band (a b : ℝ) : IsCompact (D ⁻¹' Set.Icc a b) := by
  apply (isCompact_closedBall (0 : ℂ) (2*b)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_D)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Square.norm_le z).trans (mul_le_mul_of_nonneg_left hz.2 (by norm_num))

public lemma integrableOn_band (ha : 0 < a) (b : ℝ) (hf : Continuous f) :
    IntegrableOn f (D ⁻¹' Set.Icc a b) slice := by
  rw [IntegrableOn, slice, restrict_withDensity (compact_band a b).measurableSet]
  have hm : Measurable (fun z : ℂ => (kernel3 ‖z‖).toNNReal) :=
    Measurable.real_toNNReal (by unfold kernel3; fun_prop)
  apply (integrable_withDensity_iff_integrable_smul hm).mpr
  change IntegrableOn _ _ _
  apply ContinuousOn.integrableOn_compact (compact_band a b)
  intro z hz
  have h : 0 < ‖z‖ := (ha.trans_le hz.1).trans_le (D_le_norm z)
  apply ContinuousAt.continuousWithinAt
  simp only [NNReal.smul_def]
  unfold kernel3
  fun_prop (disch := positivity)

public lemma Band.support (hf : Band a b f) : Function.support f ⊆ D ⁻¹' Set.Icc a b := by
  intro z hz
  obtain ⟨ha,hb⟩ := hf.mem z (lt_of_le_of_ne (hf.nonneg z) (Ne.symm hz))
  exact ⟨ha.le,hb.le⟩

public lemma Band.integrable [BetaAPI] (hf : Band a b f) :
    Integrable (fun v => f v.snd) liquid3 := by
  let s := {v : Space | D v.snd ∈ Set.Icc a b}
  have hc : IsClosed s := isClosed_Icc.preimage (by fun_prop)
  have hn : sᶜ ∈ 𝓝 (0 : Space) :=
    hc.isOpen_compl.mem_nhds (fun h => hf.pos.not_ge (h.1.trans_eq D_zero))
  have fin : liquid3 s < ⊤ := by simpa using lt_top_iff_ne_top.mpr (BetaAPI.finite hn)
  have cont := hf.pl.continuous
  obtain ⟨M,hM⟩ := (compact_band a b).exists_bound_of_continuousOn cont.continuousOn
  have h : Function.support (fun v : Space => f v.snd) ⊆ s := fun _ hv => hf.support hv
  apply (integrableOn_iff_integrable_of_support_subset h).mp
  refine IntegrableOn.of_bound fin (by fun_prop) M ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with v hv
  exact hM _ hv

public lemma overlap_band {g} (B C : Body) (hf : Band a b f) (hg : Band a b g) :
    Integrable (overlap B C f g) (volume.prod slice) := by
  have ca := hf.pl.continuous
  have cb := hg.pl.continuous
  refine Edge.diff_int_local ?_ (compact_band a b).measurableSet (by fun_prop)
    (by fun_prop) (integrableOn_band hf.pos _ (by fun_prop))
    (integrableOn_band hf.pos _ (by fun_prop))
  intro z hz
  rw [show f z = 0 by exact not_ne_iff.mp (fun h => hz (hf.support h)),
    show g z = 0 by exact not_ne_iff.mp (fun h => hz (hg.support h)),
    sub_zero, add_zero]

variable {g : ℂ → ℝ}

public lemma integrable_upgrade [BetaAPI] (B C : Body) (hf : Band a b f) (hg : Band a b g)
    {t : ℝ} (ht : 0 < t) :
    Integrable (upgrade B C f g t) liquid3 :=
  liquidDensity.integrable_upgrade hf.integrable hg.integrable
    (by simpa using overlap_band B C hf hg) ht

public theorem upgrade_limit [BetaAPI] (B C : Body) (hf : Band a b f) (hg : Band a b g) :
    Tendsto (fun t => t * ((∫ x, upgrade B C f g t x ∂liquid3) -
      (amount f + amount g)/2)) atTop (𝓝 (excessEnergy B C f g / 2)) := by
  have : SFinite liquidDensity.slice := by rw [slice_liquidDensity]; infer_instance
  simpa only [excessEnergy, amount, slice_liquidDensity, bulk_liquidDensity] using liquidDensity.edge
    hf.integrable hg.integrable (b := B) (c := C)
    (by simpa using overlap_band B C hf hg) even_liquidDensity

/-! ## Gaussian width -/

section

open ProbabilityTheory Tensor
open scoped Real

private def gauss : AxialDensity where
  val x := Real.exp (-‖x‖ ^ 2 / 2) / Real.sqrt (2*π) ^ 2
  nonneg x := by positivity
  measurable := by fun_prop
  cont z _ := by unfold pt; fun_prop
  le_slice x z _ := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    simp only [pt_fst, pt_snd, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), norm_zero]
    gcongr
    exact norm_nonneg _

private lemma even_gauss : gauss.Even := by
  intro x z
  dsimp only [gauss]
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  simp

private lemma slice_gauss : gauss.slice = stdGaussian ℂ := by
  rw [AxialDensity.slice, stdGaussian_density, Complex.finrank_real_complex]
  congr 1
  funext z
  dsimp only [gauss]
  rw [WithLp.prod_norm_eq_of_L2]
  simp

private lemma bulk_gauss :
    gauss.bulk = ENNReal.ofReal (Real.sqrt (2*π)) • stdGaussian Space := by
  have dim : Module.finrank ℝ Space = 3 := by
    rw [(WithLp.linearEquiv ..).finrank_eq]
    simp
  rw [AxialDensity.bulk, stdGaussian_density, dim, ← withDensity_smul _ (by fun_prop)]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  dsimp only [gauss]
  congr 1
  field_simp

private lemma fst_gauss :
    (stdGaussian Space).map WithLp.fst = stdGaussian ℝ := by
  rw [stdGaussian_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  exact measurePreserving_fst.map_eq

private lemma snd_gauss :
    (stdGaussian Space).map WithLp.snd = stdGaussian ℂ := by
  rw [stdGaussian_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  exact measurePreserving_snd.map_eq

private lemma body_gauss (B : Body) : MemLp (fun z => B z) 2 (stdGaussian ℂ) := by
  obtain ⟨M,hM⟩ := B.bound
  refine (IsGaussian.memLp_two_id.norm.const_mul M).mono' (by fun_prop) ?_
  exact .of_forall fun z => (Real.norm_of_nonneg (B.nonneg z)).le.trans (hM z)

private lemma bulk_int (B : Body) : Integrable (fun v => B v.snd) gauss.bulk := by
  rw [bulk_gauss]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  have h := (body_gauss B).integrable (by norm_num)
  rw [← snd_gauss] at h
  exact h.comp_measurable (by fun_prop)

private lemma bulk_width (B : Body) : ∫ v, B v.snd ∂gauss.bulk = B.width := by
  rw [bulk_gauss, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity),
    Body.width, meanWidth_eq, ← snd_gauss]
  change _ = _ * ∫ z, B z ∂((stdGaussian Space).map WithLp.snd)
  rw [integral_map (by fun_prop) (by fun_prop)]

private lemma positive_axis :
    Real.sqrt (2*π) * (∫ x, max 0 x ∂(stdGaussian ℝ)) = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := 1) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [stdGaussian_density, Module.finrank_self]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop), ← integral_const_mul]
  rw [← h, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by positivity), pow_one]
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx), max_eq_right hx.le,
      Real.norm_of_nonneg hx.le]
    field_simp
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx),
      max_eq_left (le_of_not_gt hx), mul_zero, mul_zero]

private lemma blank_axis {t : ℝ} (ht : 0 < t) :
    ∫ v, max 0 (t*v.fst) ∂gauss.bulk = t := by
  have h := positive_axis
  rw [← fst_gauss, integral_map (by fun_prop) (by fun_prop)] at h
  have e (x) : max 0 (t*x) = t * max 0 x := by
    rw [mul_max_of_nonneg _ _ ht.le, mul_zero]
  simp_rw [e, integral_const_mul]
  rw [bulk_gauss, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity),
    h, mul_one]

private lemma blank_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun v => max 0 (t*v.fst)) gauss.bulk := by
  by_contra hn
  exact ht.ne' ((blank_axis ht).symm.trans (integral_undef hn))

private lemma overlap_gauss (B C : Body) :
    Integrable (overlap 0 0 B C) (volume.prod gauss.slice) := by
  rw [slice_gauss]
  simp only [overlap, Pi.zero_apply, sub_self, zero_add]
  exact (Edge.tent_int (by fun_prop)
      (show Integrable (fun z => (B z - C z)^2) _ from
        ((body_gauss B).sub (body_gauss C)).integrable_sq)).sub
    (Edge.tent_int measurable_const (integrable_const _))

private lemma upgrade_width (B C : Body) {t} (ht : 0 < t) :
    (∫ v, upgrade 0 0 B C t v ∂gauss.bulk) = meanWidth (B.bridge C t) - t := by
  rw [eq_sub_iff_add_eq]
  have hu := gauss.integrable_upgrade (bulk_int B) (bulk_int C) (overlap_gauss B C) ht
  have sum := integral_add hu (blank_int ht)
  have eq (v) : upgrade 0 0 B C t v + max 0 (t*v.fst) = suppFun (B.bridge C t) v := by
    simp [upgrade, B.supp_bridge]
  simp_rw [eq, blank_axis ht] at sum
  rw [← sum, bulk_gauss, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity), meanWidth_eq]

private lemma gauss_energy (B C : Body) :
    (∫ z, (B z - C z)^2 ∂(stdGaussian ℂ)) = B.energy C := by
  apply integral_stdGaussian (by fun_prop) (fun _ => sq_nonneg _)
  intro r hr z
  rw [B.smul _ hr.le, C.smul _ hr.le, ← mul_sub, mul_pow]

public theorem width_limit (B C : Body) :
    Tendsto (fun t => t * (meanWidth (B.bridge C t) - t - (B.width + C.width)/2))
      atTop (𝓝 (B.energy C / 2)) := by
  have : SFinite gauss.slice := by rw [slice_gauss]; infer_instance
  have h := gauss.edge (bulk_int B) (bulk_int C) (overlap_gauss B C) even_gauss
  simp only [Pi.zero_apply, sub_self, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, slice_gauss, bulk_width, gauss_energy] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [upgrade_width B C ht]

public lemma width_zero : (0 : Body).width = 0 := by
  rw [← bulk_width]
  simp

end

end OAI.NumberTheory.Langlands.Bose
