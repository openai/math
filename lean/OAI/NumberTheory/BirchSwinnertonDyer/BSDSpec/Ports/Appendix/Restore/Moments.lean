module
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore.Base

/-!
# Exterior expansion and moment detection by absolute means
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Metric Set Real Asymptotics
open Bornology
open scoped Topology ENNReal

namespace BSDSpec.Ports.Appendix.Restore
open Disk

variable {W : ℂ → ℝ} {μ : Mass} {K : Set ℂ} {z : ℂ} {θ q : ℝ}

def term (b : ℂ) (j : ℕ) (z : ℂ) : ℝ :=
  (b / (z^j * j)).re

private theorem log_bound (n : ℕ) {D : ℝ} {a : ℂ} (ha : ‖a‖ ≤ D) (hz : D*2 < ‖z‖) :
    |logKernel z a - log ‖z‖ + ∑ j ∈ Finset.range (n+1), term (a^j) j z| ≤
      (D / ‖z‖)^(n+1) * 2 := by
  have hd : 0 ≤ D := (norm_nonneg _).trans ha
  have hp : 0 < ‖z‖ := by linarith
  have hne : z ≠ 0 := norm_pos_iff.mp hp
  have hle : ‖-(a/z)‖ ≤ D / ‖z‖ := by rw [norm_neg, norm_div]; gcongr
  have hlt : D / ‖z‖ < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  have eq (j : ℕ) :
      ((-1)^(j+1) * (-(a/z))^j / j).re = -term (a^j) j z := by
    rw [term, pow_succ', mul_assoc, ← mul_pow, neg_one_mul, neg_one_mul, neg_neg,
      div_pow, neg_div, div_div, Complex.neg_re]
  have bd := Complex.norm_log_sub_logTaylor_le n (z := -(a/z)) (by linarith)
  have h := (Complex.abs_re_le_norm _).trans bd
  rw [Complex.sub_re, Complex.log_re, Complex.logTaylor, Complex.re_sum] at h
  simp_rw [eq] at h
  have hz' : 0 < ‖z - a‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    rintro rfl
    linarith
  rw [show 1 + -(a/z) = (z-a)/z by field_simp; ring, norm_div,
    Real.log_div hz'.ne' hp.ne', Finset.sum_neg_distrib, sub_neg_eq_add] at h
  have hb : 0 < 1 - ‖-(a/z)‖ := by linarith
  refine h.trans ((div_le_self (by positivity) (by simp)).trans ?_)
  gcongr
  exact (inv_le_iff_one_le_mul₀ hb).mpr (by linarith)

private theorem single (hK : IsCompact K) (ν : Measure ℂ) [IsLocallyFiniteMeasure ν] (n : ℕ) :
    (fun z => (∫ a in K, logKernel z a ∂ν) - ν.real K * log ‖z‖ +
      ∑ j ∈ Finset.range (n+1), term (∫ a in K, a ^ j ∂ν) j z) =O[cobounded ℂ]
        fun z => (‖z‖^(n+1))⁻¹ := by
  obtain ⟨D,hD⟩ := hK.isBounded.exists_norm_le
  apply IsBigO.of_bound (D^(n+1) * 2 * ν.real K)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (D*2))] with z hz
  have hl : IntegrableOn (logKernel z) K ν :=
    ContinuousOn.integrableOn_compact hK ((continuousOn_const.sub continuousOn_id).norm.log
      (fun a ha => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by
        change z ≠ a; rintro rfl; linarith [hD _ ha, norm_nonneg z]))))
  have hd (j : ℕ) : IntegrableOn (fun a => a^j / (z^j * j)) K ν :=
    ContinuousOn.integrableOn_compact hK
      (by simp_rw [div_eq_mul_inv]; exact (continuousOn_id.pow _).mul continuousOn_const)
  have ht (j : ℕ) : IntegrableOn (fun a => term (a^j) j z) K ν := (hd j).re
  have eq (j : ℕ) : (∫ a in K, term (a^j) j z ∂ν) = term (∫ a in K, a^j ∂ν) j z := by
    refine (integral_re (hd j)).trans ?_
    rw [integral_div]
    rfl
  have hc : IntegrableOn (fun _ => log ‖z‖) K ν :=
    continuousOn_const.integrableOn_compact hK
  simp_rw [← eq]
  rw [← integral_finsetSum _ (fun j _ => ht j), ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub hl hc,
    ← integral_add (Integrable.sub' hl hc) (integrable_finsetSum _ (fun j _ => ht j))]
  refine (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    (fun a ha => log_bound n (hD a ha) hz)).trans_eq ?_
  rw [div_pow, norm_of_nonneg (by positivity : 0 ≤ (‖z‖^(n+1))⁻¹)]
  ring

theorem exterior (hK : IsCompact K) (μ : Mass) (n : ℕ) :
    (fun z => V μ K z - μ.val K * log ‖z‖ +
      ∑ j ∈ Finset.range (n+1), term (moment μ K j) j z) =O[cobounded ℂ]
        fun z => (‖z‖^(n+1))⁻¹ := by
  refine ((single hK μ.pos n).sub (single hK μ.neg n)).congr_left fun z => ?_
  simp only [V, Mass.val, term, moment, sub_div, Complex.sub_re, Finset.sum_sub_distrib]
  ring

theorem mass_ext (hK : IsCompact K) (μ : Mass) :
    Tendsto (fun z => V μ K z - μ.val K * log ‖z‖) (cobounded ℂ) (𝓝 0) := by
  have h := exterior hK μ 0
  simp [term] at h
  exact h.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop)

theorem small (hK : IsCompact K) (μ : Mass) :
    V μ K =o[cobounded ℂ] norm := by
  have ht := tendsto_norm_cobounded_atTop (E := ℂ)
  have h : (fun z => V μ K z - μ.val K * log ‖z‖) =o[cobounded ℂ] norm :=
    ((mass_ext hK μ).isBigO_one ℝ).trans_isLittleO
      ((isLittleO_const_id_atTop 1).comp_tendsto ht)
  refine (h.add ((isLittleO_log_id_atTop.comp_tendsto ht).const_mul_left (μ.val K))).congr_left ?_
  intro z; simp

-- Absolute mean decay implies a.e. convergence on the fixed disk along a sequence.
private theorem subsequence (hi : LocallyIntegrable W) (d : Decay W θ q) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      ∀ᵐ w ∂(volume.restrict (closedBall (1 : ℂ) θ)),
        Tendsto (fun n => r n ^ q * W (r n • w)) atTop (𝓝 0) := by
  let F (R : ℝ) (z : ℂ) := R ^ q * W (R • z)
  let s := closedBall (1 : ℂ) θ
  have hc : IsCompact s := isCompact_closedBall ..
  have h (R) : IntegrableOn (F R) s := by
    apply Integrable.const_mul
    by_cases hr : R = 0
    · subst R
      simp_rw [zero_smul]
      exact continuousOn_const.integrableOn_compact hc
    have hk := hc.image (continuous_const_smul R)
    have hd := (hi.integrableOn_isCompact hk).integrable_indicator hk.measurableSet
    exact (hd.comp_smul hr).integrableOn.congr_fun
      (fun _ hz => indicator_of_mem (mem_image_of_mem _ hz) _) hc.measurableSet
  refine (show TendstoInMeasure (volume.restrict s) F atTop 0 from ?_).exists_seq_tendsto_ae'
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.tendsto_ofReal (IsLittleO.tendsto_div_nhds_zero d)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simp only [sub_zero, eLpNorm_one_eq_lintegral_enorm (h R).aestronglyMeasurable,
    Real.enorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal (h R).abs (Eventually.of_forall fun _ => abs_nonneg _)]
  simp only [F, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR q), integral_const_mul]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => |W z|) _ hR]
  unfold s
  rw [Complex.finrank_real_complex, smul_closedBall' hR.ne', Complex.real_smul, mul_one,
    mul_comm ‖R‖, Real.norm_of_nonneg hR.le, Real.rpow_sub hR, Real.rpow_two, smul_eq_mul]
  congr 1
  field_simp

private theorem ray {w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun R : ℝ => R • w) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp_rw [norm_smul]
  exact tendsto_id.atTop_mul_const (norm_pos_iff.mpr hw) |>.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [id_eq, norm_of_nonneg hR])

private theorem mass_test (hK : IsCompact K) {b : ℝ} (hθ : 0 < θ)
    (hi : LocallyIntegrable (fun z => V μ K z + b))
    (d : Decay (fun z => V μ K z + b) θ 0) : μ.val K = 0 ∧ b = 0 := by
  obtain ⟨r,hr,ha⟩ := subsequence hi d
  simp only [Real.rpow_zero, one_mul] at ha
  have := ae_restrict_neBot.mpr (measure_closedBall_pos volume (1 : ℂ) hθ).ne'
  obtain ⟨w,hz,hw⟩ :=
    (ha.and (ae_restrict_of_ae (show ∀ᵐ w : ℂ ∂volume, w ≠ 0 by simp [ae_iff]))).exists
  have hf := (ray hw).comp hr
  let l (n : ℕ) := log ‖r n • w‖
  have hl : Tendsto l atTop atTop :=
    tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp hf)
  have ht : Tendsto (fun n => μ.val K * l n) atTop (𝓝 (-b)) := by
    have h := (hz.sub_const b).sub ((mass_ext hK μ).comp hf)
    simpa [l, Function.comp_def] using h
  have hm : μ.val K = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds ((ht.div_atTop hl).congr' ?_)
    filter_upwards [hl.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    exact mul_div_cancel_right₀ _ hn.ne'
  simp only [hm, zero_mul] at ht
  exact ⟨hm, neg_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds)⟩

private theorem away {w : ℂ} (hθ : θ < 1) (hw : w ∈ closedBall (1 : ℂ) θ) : w ≠ 0 := by
  rintro rfl
  exact (not_le.mpr hθ) (by simpa [mem_closedBall] using hw)

private theorem term_detect {b : ℂ} {j : ℕ} (hj : j ≠ 0) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (h : term b j =ᵐ[volume.restrict (closedBall 1 θ)] 0) : b = 0 := by
  by_contra hb
  have hj' : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  let f (w : ℂ) := b / (w^j * j)
  have hd := (hasStrictDerivAt_const _ b).div ((hasStrictDerivAt_pow j 1).mul_const (j : ℂ))
    (by simp [hj'])
  have hm : map f (𝓝 1) = 𝓝 (f 1) := hd.map_nhds_eq (by simp [hb, hj'])
  have hz : ∀ᶠ z in 𝓝 (f 1), z.re = 0 := by
    rw [← hm, eventually_map]
    have hc : ContinuousOn f (closedBall 1 θ) :=
      continuousOn_const.div ((continuousOn_id.pow _).mul continuousOn_const)
        (fun _ hw => mul_ne_zero (pow_ne_zero _ (away hθ.2 hw)) hj')
    have he := Measure.eqOn_of_ae_eq h (Complex.continuous_re.comp_continuousOn hc)
      continuousOn_const (by rw [interior_closedBall, closure_ball _ hθ.1.ne']; exact hθ.1.ne')
    filter_upwards [closedBall_mem_nhds (1:ℂ) hθ.1] using fun w hw => he hw
  obtain ⟨r,hr,hd⟩ := nhds_basis_closedBall.eventually_iff.mp hz
  have he := hd (show f 1 + r ∈ closedBall (f 1) r by simp [mem_closedBall, abs_of_pos hr])
  simp [hz.self_of_nhds, hr.ne'] at he

theorem moment_zero (μ : Mass) (K : Set ℂ) : moment μ K 0 = μ.val K := by
  simp [moment, Mass.val]

private theorem leading (hK : IsCompact K) (hm : μ.val K = 0) {j : ℕ}
    (hl : ∀ i < j, moment μ K i = 0) :
    (fun z => V μ K z + term (moment μ K j) j z) =O[cobounded ℂ]
        fun z => (‖z‖^(j+1))⁻¹ := by
  refine (exterior hK μ j).congr_left fun z => ?_
  rw [hm, zero_mul, sub_zero, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi => by rw [hl i (Finset.mem_range.mp hi)]; simp [term]), zero_add]

theorem error (hK : IsCompact K) {j : ℕ}
    (h : ∀ i ≤ j, moment μ K i = 0) :
    V μ K =O[cobounded ℂ] fun z => (‖z‖^(j+1))⁻¹ := by
  have hm : μ.val K = 0 := by simpa [moment_zero] using h 0 (Nat.zero_le j)
  simpa [h j le_rfl, term] using leading (j := j) hK hm fun i hi => h i hi.le

private theorem term_smul (b : ℂ) (j : ℕ) (w : ℂ) {R : ℝ} (hR : 0 < R) :
    R^j * term b j (R • w) = term b j w := by
  rw [term, ← show ∀ x : ℝ, ∀ y : ℂ, ((x:ℂ) * y).re = x * y.re by simp,
    Complex.real_smul, Complex.ofReal_pow, mul_pow, mul_assoc, ← mul_div_assoc,
    mul_div_mul_left _ _ (by exact_mod_cast (pow_ne_zero j hR.ne'))]
  rfl

private theorem moment_vanish (hK : IsCompact K) (hm : μ.val K = 0)
    (hi : LocallyIntegrable (V μ K)) (hθ : θ ∈ Ioo (0:ℝ) 1) (hq : 0 ≤ q)
    (d : Decay (V μ K) θ q) : ∀ j ≤ ⌊q⌋₊, moment μ K j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj0 : j = 0
    · rw [hj0, moment_zero, hm]; simp
    obtain ⟨r,hr,ha⟩ := subsequence hi (d.weaken ((Nat.le_floor_iff hq).mp hj))
    simp only [Real.rpow_natCast] at ha
    apply term_detect hj0 hθ
    filter_upwards [ha, ae_restrict_mem measurableSet_closedBall] with w hz hw
    have hn := away hθ.2 hw
    have bd := ((isBigO_refl (fun R : ℝ => R^j) _).mul
      ((leading (j := j) hK hm (fun i h => ih i h (h.le.trans hj))).comp_tendsto (ray hn)))
    have ht : Tendsto (fun R : ℝ => R^j * (‖R • w‖ ^ (j+1))⁻¹) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp
        (tendsto_id.atTop_mul_const (pow_pos (norm_pos_iff.mpr hn) (j+1)))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      simp only [Function.comp_apply, id_eq, norm_smul, norm_of_nonneg hR.le, mul_pow, pow_succ]
      field_simp
    have hd := ((bd.trans_tendsto ht).comp hr).sub hz
    rw [sub_zero] at hd
    refine tendsto_nhds_unique tendsto_const_nhds (hd.congr' ?_)
    filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    simp only [Function.comp_apply, mul_add, term_smul _ _ _ hn, add_sub_cancel_left]

theorem from_exterior {j : ℕ} (h : W =O[cobounded ℂ] fun z => (‖z‖^j)⁻¹) (hq : q < j)
    (hθ : θ ∈ Ioo (0:ℝ) 1) : Decay W θ q := by
  have hp : 0 < 1 - θ := sub_pos.mpr hθ.2
  refine IsBigO.trans_isLittleO ?_ (little_rpow (a := 2 - j) (by linarith))
  obtain ⟨c,hc,h⟩ := h.exists_pos
  obtain ⟨L,hL⟩ := far h.bound
  apply IsBigO.of_bound (c * π * θ^2 / (1-θ)^j)
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (L/(1-θ))] with R hR hR'
  refine (norm_setIntegral_le_of_norm_le_const
    (C := c * (((1-θ)*R)^j)⁻¹) measure_closedBall_lt_top ?_).trans_eq ?_
  · intro z hz
    have hle : (1-θ)*R ≤ ‖z‖ := by
      have := norm_sub_norm_le (R : ℂ) z
      rw [Complex.norm_real, norm_of_nonneg hR.le, ← dist_eq_norm, dist_comm] at this
      linarith [mem_closedBall.mp hz]
    rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    refine (hL z (((div_le_iff₀' hp).mp hR').trans hle)).trans ?_
    rw [norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ j)⁻¹)]
    gcongr
  · rw [area (mul_pos hθ.1 hR), norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_sub hR,
      Real.rpow_two, Real.rpow_natCast, mul_pow]
    ring

/-- Comparison with compact exceptions. -/
theorem compare (hc : Curvature W μ) (hn : Normalized W)
    (hK : IsCompact K) (ht : Tests μ K) : CompactComparison W μ K := by
  have hs := ht.supported hK.isClosed
  have hv := hs.curvature_V hK
  obtain ⟨b,hb⟩ := ambiguity hc hv hn (small hK μ)
  obtain ⟨η,hη,hd⟩ := hn.decay
  obtain ⟨hm,rfl⟩ := mass_test hK hη (hn.locallyIntegrable.congr hb)
    ((decay_congr hb).mp (decay_zero.mpr hd))
  simp only [add_zero] at hb
  refine ⟨hs, hm, represents_V hK hb, ?_, ?_⟩
  · intro θ q hθ hq
    rw [decay_congr hb]
    exact ⟨moment_vanish hK hm hv.locallyIntegrable hθ hq, fun h =>
      from_exterior (error hK h) (by push_cast; exact Nat.lt_floor_add_one _) hθ⟩
  · intro θ q hθ hq d i
    have h := moment_vanish hK hm hv.locallyIntegrable hθ hq ((decay_congr hb).mp d)
    rw [← i.zero h]
    exact hb

end BSDSpec.Ports.Appendix.Restore

end OAI.NumberTheory.BirchSwinnertonDyer
