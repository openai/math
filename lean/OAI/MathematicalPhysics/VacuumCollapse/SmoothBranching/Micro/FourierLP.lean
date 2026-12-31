module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth cutoffs and Littlewood–Paley kernels

A multiplier sampled from a fixed Euclidean profile acts by
averaging translates against a rescaled kernel. Consequences:
weighted sup bounds, approximation, Bernstein estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ComplexConjugate

open MeasureTheory Physical
open scoped ContDiff FastInstances FastInstances.Normed

variable {n : ℕ} {m : V n → ℂ} {R : ℝ}

/-- Frequency multiplier with profile `m`, at scale `R`. -/
def profOp (m : V n → ℂ) (R : ℝ) : Op (Λ n) (Λ n) :=
  diagOp (fun k => m (R⁻¹ • freq k))

theorem profOp_apply (m : V n → ℂ) (R) (a) (k) :
    profOp m R a k = m (R⁻¹ • freq k) * a k :=
  diagOp_apply _ _ _

/-! ## Kernel formula -/

private theorem dom_translate {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : V n → E} {g : V n → 𝕜} (pf : TPer f) (hf : Continuous f) (hg : Integrable g) (δ : ℝ) :
    DomFields volume (fun y x => g y • f (x - δ • y)) := by
  obtain ⟨C,hC⟩ := pf.exists_bound hf
  refine ⟨fun x => hg.aestronglyMeasurable.smul (hf.comp (by fun_prop)).aestronglyMeasurable,
    .of_forall (fun _ => by fun_prop), _, hg.norm.mul_const C, .of_forall fun y x => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

section
variable {f g : V n → ℂ}

theorem analyze_kernel (pf : TPer f) (hf : Continuous f) (hg : Integrable g) (R : ℝ) :
    analyze (fun x => ∫ y, g y * f (x - R⁻¹ • y)) = profOp (ft g) R (analyze f) := by
  funext k
  refine ((dom_translate pf hf hg R⁻¹).analyze_integral k).trans ?_
  rw [profOp_apply, ft, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change analyze (g y • (fun x => f (x - R⁻¹ • y))) k = _
  simp_rw [sub_eq_add_neg]
  rw [map_smul, Pi.smul_apply, pf.analyze_comp_add (integrable_tvol hf), osc,
    dotProduct_neg, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_comm (g y), smul_eq_mul]

theorem synth_profOp (pf : TPer f) (hf : Continuous f) (hm : Continuous m) (hi : Integrable m)
    (hk : Integrable (ift m)) (hs : Summable (profOp m R (analyze f))) (x) :
    synth (profOp m R (analyze f)) x = ∫ y, ift m y * f (x - R⁻¹ • y) := by
  have id := analyze_kernel pf hf hk R
  rw [show ft (ift m) = m from funext fun _ => ft_ift hi hk hm.continuousAt] at id
  rw [← id] at hs ⊢
  rw [synth_analyze _ _ hs]
  · exact tper_integral (.of_forall fun y =>
      (pf.comp_add _).map fun z => ift m y * z)
  · exact (dom_translate pf hf hk _).continuous

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {f : V n → E}

theorem lift_profOp (pf : TPer f) (hf : Continuous f) (hm : Continuous m) (hi : Integrable m)
    (hk : Integrable (ift m)) (hs : ∀ L, Summable (profOp m R (rayAnalyze L f))) (x) :
    lift (profOp m R) f x = ∫ y, (ift m y).re • f (x - R⁻¹ • y) := by
  refine real_dual_ext fun L => ?_
  have p := pf.map (fun v => (↑(L v) : ℂ))
  have c := Complex.continuous_ofReal.comp (L.continuous.comp hf)
  rw [lift_real, rayAnalyze_def, synth_profOp p c hm hi hk (hs L),
    ← L.integral_comp_comm ((dom_translate pf hf (g := fun y => (ift m y).re) hk.re R⁻¹).integrable x)]
  refine (integral_re ((dom_translate p c hk R⁻¹).integrable x)).symm.trans ?_
  exact integral_congr_ae (.of_forall fun y => by simp)

/-! ## Profiles -/

structure IsProfile (m : V n → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ m
  compact : HasCompactSupport m

def profileMass (m : V n → ℂ) (d : ℕ) : ℝ :=
  ∫ y, ‖ift m y‖ * brk y ^ d

theorem profileMass_nonneg (m : V n → ℂ) (d : ℕ) : 0 ≤ profileMass m d :=
  integral_nonneg fun y => mul_nonneg (norm_nonneg _) (pow_nonneg (brk_nonneg y) _)

namespace IsProfile

variable (h : IsProfile m)
include h

theorem fin (hR : 0 < R) (a : Arr (Λ n)) : FinSupp (profOp m R a) := by
  obtain ⟨c,hc⟩ := h.compact.isCompact.isBounded.exists_norm_le
  refine (freqBall n (R*c)).finite_toSet.subset (fun k hk => ?_)
  rw [Function.mem_support, profOp_apply] at hk
  have hj := hc _ (subset_closure (show R⁻¹ • freq k ∈ Function.support m from
    left_ne_zero_of_mul hk))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR] at hj
  exact mem_freqBall.mpr hj

theorem integrable : Integrable m :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem kernel : Integrable (ift m) :=
  integrable_ift (h.smooth.of_le (WithTop.coe_le_coe.mpr le_top)) h.compact (Nat.lt_succ_self _)

theorem decay (k : ℕ) : ∃ C, ∀ y, ‖ift m y‖ * brk y ^ k ≤ C := by
  obtain ⟨B, hB⟩ := ((List.finite_length_le (Fin n) k).image
    (fun l => ∫ x, ‖pds l m x‖)).bddAbove
  have hc : ContDiff ℝ k m := h.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hb (l : List (Fin n)) (hl : l.length ≤ k) :
      ∫ x, ‖pds l m x‖ ≤ B * 1⁻¹ ^ l.length := by
    rw [inv_one, one_pow, mul_one]
    exact hB ⟨l, hl, rfl⟩
  have H := norm_ift_decay_of_integrable one_pos hc (integrable_pds hc h.compact) hb
  simp only [one_smul] at H
  exact ⟨_, H⟩

theorem integrable_mass (d : ℕ) : Integrable (fun y => ‖ift m y‖ * brk y ^ d) := by
  obtain ⟨C,hC⟩ := h.decay (d + (n+1))
  refine ((integrable_brk_inv_pow (k := n+1) (by simp)).const_mul C).mono'
    (((continuous_ift h.integrable).norm.mul (continuous_brk.pow d)).aestronglyMeasurable)
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (brk_nonneg _) _)),
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos (brk_pos _) _), mul_assoc, ← pow_add]
  exact hC y

theorem synth_eq {f : V n → ℂ} (pf : TPer f) (hf : Continuous f) (hR : 0 < R) (x) :
    synth (profOp m R (analyze f)) x = ∫ y, ift m y * f (x - R⁻¹ • y) :=
  synth_profOp pf hf h.smooth.continuous h.integrable h.kernel (h.fin hR _).summable x

theorem lift_eq (pf : TPer f) (hf : Continuous f) (hR : 0 < R) (x) :
    lift (profOp m R) f x = ∫ y, (ift m y).re • f (x - R⁻¹ • y) :=
  lift_profOp pf hf h.smooth.continuous h.integrable h.kernel
    (fun _ => (h.fin hR _).summable) x

theorem norm_synth {f : V n → ℂ} (pf : TPer f) (hf : Continuous f) (hR : 0 < R)
    {d : ℕ} {x} {A : ℝ} (hb : ∀ y, ‖f (x-y)‖ ≤ brk (R • y) ^ d * A) :
    ‖synth (profOp m R (analyze f)) x‖ ≤ profileMass m d * A := by
  rw [h.synth_eq pf hf hR, profileMass, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h.integrable_mass d).mul_const A)
    (.of_forall fun y => ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [smul_smul, hR.ne'] using hb (R⁻¹ • y))
    (norm_nonneg _)

theorem norm_lift (pf : TPer f) (hf : Continuous f) (hR : 0 < R)
    {d : ℕ} {x} {A : ℝ} (hb : ∀ y, ‖f (x-y)‖ ≤ brk (R • y) ^ d * A) :
    ‖lift (profOp m R) f x‖ ≤ profileMass m d * A := by
  apply real_dual_norm
  intro L hL
  rw [lift_real, Real.norm_eq_abs, rayAnalyze_def]
  refine (Complex.abs_re_le_norm _).trans
    (h.norm_synth (pf.map (fun v => (↑(L v) : ℂ))) (by fun_prop) hR fun y => ?_)
  rw [Complex.norm_real]
  exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hb y))

theorem mass0 :
    ∫ y, (ift m y).re = (m 0).re := by
  have e := ft_ift h.integrable h.kernel (h.smooth.continuous.continuousAt (x := 0))
  simp [ft] at e
  rw [← e]
  exact integral_re h.kernel

theorem lift_sub (pf : TPer f) (hf : Continuous f) (hR : 0 < R) (x) :
    lift (profOp m R) f x - (m 0).re • f x =
      ∫ y, (ift m y).re • (f (x - R⁻¹ • y) - f x) := by
  have hi : Integrable (fun y => (ift m y).re) := h.kernel.re
  simp only [smul_sub]
  rw [integral_sub ((dom_translate pf hf hi R⁻¹).integrable x) (hi.smul_const _),
    integral_smul_const, h.mass0, h.lift_eq pf hf hR]

omit h [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem shift_tendsto (pf : TPer f) (hf : Continuous f) (y : V n) :
    Tendsto (fun p : ℝ × V n => f (p.2 - p.1⁻¹ • y) - f p.2) (atTop ×ˢ ⊤) (𝓝 0) := by
  have t : Tendsto (fun p : ℝ × V n => (p.2, p.2 - p.1⁻¹ • y)) (atTop ×ˢ ⊤)
      (uniformity (V n)) := by
    rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    simp only [Function.comp_def, sub_right_comm _ _ (Prod.snd _), sub_self, zero_sub]
    rw [show (0 : V n) = -((0 : ℝ) • y) by simp]
    exact ((tendsto_inv_atTop_zero.comp tendsto_fst).smul tendsto_const_nhds).neg
  have u := Tendsto.comp (pf.uniformContinuous hf) t
  rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff] at u
  exact u

theorem tendsto_lift (pf : TPer f) (hf : Continuous f) :
    TendstoUniformly (fun R => lift (profOp m R) f) (fun x => (m 0).re • f x) atTop := by
  obtain ⟨C,hC⟩ := pf.exists_bound hf
  rw [tendstoUniformly_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
  refine Tendsto.congr' (f₁ := fun p : ℝ × V n =>
    ∫ y, (ift m y).re • (f (p.2 - p.1⁻¹ • y) - f p.2)) ?_ ?_
  · exact (tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))).mono
      (fun _ hr => (h.lift_sub pf hf hr _).symm)
  rw [show (0:E) = ∫ _ : V n, (0:E) from (integral_zero ..).symm]
  have hi : Integrable (fun y => (ift m y).re) := h.kernel.re
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => hi.aestronglyMeasurable.smul (Continuous.aestronglyMeasurable (by fun_prop)))
    (.of_forall fun p => .of_forall fun y => ?_)
    (hi.norm.mul_const (C+C)) (.of_forall fun y => ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) (norm_nonneg _)
  · simpa only [smul_zero] using (shift_tendsto pf hf y).const_smul ((ift m y).re)

end IsProfile

/-! ## Differentiation -/

namespace Physical

variable {T : Op (Λ n) (Λ n)} {s : ℝ} {l : List (Fin n)}

theorem contDiff_lift (hf : ∀ L, Fits (sob s) (T (rayAnalyze L f))) {k : ℕ}
    (hs : k + (n : ℝ) / 2 < s) :
    ContDiff ℝ k (lift T f) := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hg : ContDiff ℝ k (e ∘ lift T f) := by
    rw [contDiff_pi]
    intro i
    let L := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    change ContDiff ℝ k (fun x => L (lift T f x))
    simp_rw [lift_real]
    exact Complex.reCLM.contDiff.comp ((hf L).contDiff_synth hs)
  convert e.symm.contDiff.comp hg
  funext x
  exact (e.symm_apply_apply _).symm

theorem pds_lift (hf : ∀ L, Fits (sob s) (T (rayAnalyze L f)))
    (hs : l.length + (n : ℝ) / 2 < s) :
    pds l (lift T f) = lift (diffsOp l ∘ₗ T) f := by
  funext x
  refine real_dual_ext fun L => ?_
  rw [← pds_clm_comp L (contDiff_lift hf hs).contDiffAt]
  simp only [lift_real, LinearMap.comp_apply]
  rw [← (hf L).pds_synth hs]
  exact pds_clm_comp Complex.reCLM ((hf L).contDiff_synth hs).contDiffAt

end Physical

private theorem diffWord_scale (l : List (Fin n)) (r : ℝ) (ξ) :
    diffWord l (r • ξ) = (↑(r ^ l.length) : ℂ) * diffWord l ξ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [diffWord_cons, ih, Pi.smul_apply, smul_eq_mul, diffWord_cons, List.length_cons,
      pow_succ, Complex.ofReal_mul, Complex.ofReal_mul]
    ring

private theorem diffWord_smooth (l : List (Fin n)) : ContDiff ℝ ∞ (diffWord l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    exact ContDiff.mul
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞
        (fun x : V n => x i) from contDiff_pi.mp contDiff_id i))) ih

theorem diffs_profOp (m : V n → ℂ) (hR : 0 < R) (l) :
    diffsOp l ∘ₗ profOp m R = R ^ l.length • profOp (diffWord l * m) R := by
  refine LinearMap.ext fun a => funext fun k => ?_
  have h := diffWord_scale l R (R⁻¹ • freq k)
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at h
  rw [LinearMap.comp_apply, diffsOp_apply, profOp_apply, h,
    LinearMap.smul_apply, Pi.smul_apply, Complex.real_smul, profOp_apply, Pi.mul_apply]
  ring

theorem profOp_comm (m : V n → ℂ) (R : ℝ) (l) :
    diffsOp l ∘ₗ profOp m R = profOp m R ∘ₗ diffsOp l :=
  LinearMap.ext fun _ => funext fun _ => mul_left_comm _ _ _

namespace IsProfile
open SmoothBranching.Extensions

variable (h : IsProfile m)
include h

theorem mul_left {g : V n → ℂ} (hg : ContDiff ℝ ∞ g) : IsProfile (g * m) :=
  ⟨hg.mul h.smooth, h.compact.mul_left⟩

theorem word (l) : IsProfile (diffWord l * m) :=
  h.mul_left (diffWord_smooth _)

theorem smooth_lift (hR : 0 < R) (f : V n → E) :
    ContDiff ℝ ∞ (lift (profOp m R) f) :=
  contDiff_infty.mpr fun _ =>
    contDiff_lift (fun _ => (h.fin hR _).fits _) (lt_add_one _)

theorem pds_scale (hR : 0 < R) (f : V n → E) (l) :
    pds l (lift (profOp m R) f) =
      R ^ l.length • lift (profOp (diffWord l * m) R) f := by
  rw [pds_lift (fun _ => (h.fin hR _).fits _) (lt_add_one _),
    diffs_profOp m hR, map_smul, LinearMap.smul_apply]

theorem pds_comm (hR : 0 < R) (pf : TPer f) {l : List (Fin n)}
    (hf : ContDiff ℝ l.length f) :
    pds l (lift (profOp m R) f) = lift (profOp m R) (pds l f) := by
  rw [pds_lift (fun _ => (h.fin hR _).fits _) (lt_add_one _), profOp_comm]
  exact (sends_pds pf hf).lift_comp _

theorem norm_pds (pf : TPer f) (hf : Continuous f) (hR : 0 < R)
    {d : ℕ} {x} {A : ℝ} (hb : ∀ y, ‖f (x-y)‖ ≤ brk (R • y) ^ d * A) (l) :
    ‖pds l (lift (profOp m R) f) x‖ ≤
      R ^ l.length * (profileMass (diffWord l * m) d * A) := by
  rw [h.pds_scale hR, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((h.word l).norm_lift pf hf hR hb) (by positivity)

theorem tendsto_pds (pf : TPer f) {l : List (Fin n)} (hf : ContDiff ℝ l.length f) :
    TendstoUniformly (fun R => pds l (lift (profOp m R) f))
      (fun x => (m 0).re • pds l f x) atTop := by
  intro U hU
  filter_upwards [h.tendsto_lift (pf.pds l)
    (hf.pds l (m := 0) (by simp)).continuous U hU, eventually_gt_atTop 0] with R hr hr'
  rwa [h.pds_comm hr' pf hf]

end IsProfile

/-! ## Low-pass approximation -/

def lowProfile : V n → ℂ := fun ξ => lpLowSym 1 ξ

theorem isProfile_low : IsProfile (n := n) lowProfile :=
  ⟨Complex.ofRealCLM.contDiff.comp (contDiff_lpLowSym 1),
    .of_support_subset_isCompact (isCompact_closedBall 0 2) fun ξ hξ => by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine le_of_not_ge fun h => hξ ?_
      rw [lowProfile, lpLowSym_one_large (h.trans (norm_le_eucl ξ)), Complex.ofReal_zero]⟩

theorem lowProfile_zero : lowProfile (0 : V n) = 1 := by
  rw [lowProfile, lpLowSym_one_small (by simp [eucl]), Complex.ofReal_one]

theorem lpLowC_profOp (R) : lpLowC (n := n) R = profOp lowProfile R := by
  ext a k
  rw [lpLowC_apply, profOp_apply, lowProfile, lpLowSym_dilate]

theorem tendsto_lpLow (pf : TPer f) (hf : Continuous f) :
    TendstoUniformly (fun R => lift (lpLowC R) f) f atTop := by
  simpa only [← lpLowC_profOp, lowProfile_zero, Complex.one_re, one_smul]
    using isProfile_low.tendsto_lift pf hf

theorem tendsto_pds_lpLow (pf : TPer f) {l : List (Fin n)} (hf : ContDiff ℝ l.length f) :
    TendstoUniformly (fun R => pds l (lift (lpLowC R) f)) (pds l f) atTop := by
  simpa only [← lpLowC_profOp, lowProfile_zero, Complex.one_re, one_smul]
    using isProfile_low.tendsto_pds pf hf

theorem norm_lift_lpLow (pf : TPer f) (hf : Continuous f) (hR : 0 < R)
    {A : ℝ} (hb : ∀ x, ‖f x‖ ≤ A) (x) :
    ‖lift (lpLowC R) f x‖ ≤ profileMass (n := n) lowProfile 0 * A := by
  rw [lpLowC_profOp]
  exact isProfile_low.norm_lift pf hf hR (fun y => by simpa using hb (x-y))

theorem norm_synth_lpLow {a : Arr (Λ n)} (ha : Summable a) (hR : 0 < R)
    {A : ℝ} (hb : ∀ x, ‖synth a x‖ ≤ A) (x) :
    ‖synth (lpLowC R a) x‖ ≤ profileMass (n := n) lowProfile 0 * A := by
  rw [lpLowC_profOp, ← analyze_synth ha]
  exact isProfile_low.norm_synth (tper_synth _) (continuous_synth ha) hR
    (fun y => by simpa using hb (x-y))

theorem norm_vsynth_lpLow {I : Type} [Fintype I] {a : FSeq n I}
    (ha : ∀ i, Summable (pr i a)) (hR : 0 < R) {A : ℝ} (hb : ∀ x, ‖vsynth a x‖ ≤ A) (x) :
    ‖vsynth (lpLow R a) x‖ ≤ profileMass (n := n) lowProfile 0 * A := by
  have hA := (norm_nonneg _).trans (hb 0)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (profileMass_nonneg _ _) hA)]
  intro i
  rw [vsynth_apply, pr_lpLow]
  exact norm_synth_lpLow (ha i) hR (fun x => by
    rw [← vsynth_apply]; exact (norm_le_pi_norm _ _).trans (hb x)) x

/-- Band profile, used at scales strictly above one. -/
def bandProfile : V n → ℂ := fun ξ => (↑(lpMother ξ ^ 2) : ℂ)

theorem isProfile_band : IsProfile (n := n) bandProfile :=
  ⟨Complex.ofRealCLM.contDiff.comp (contDiff_lpMother.pow _),
    .of_support_subset_isCompact (isCompact_closedBall 0 2) fun ξ hξ => by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine le_of_not_ge fun h => hξ ?_
      have h' := h.trans (norm_le_eucl ξ)
      rw [bandProfile, lpMother_sq, lpLowSym_one_large h', lpLowSym_one_large, sub_self,
        Complex.ofReal_zero]
      rw [eucl_smul, abs_of_pos (by norm_num)]
      linarith only [h']⟩

theorem lpBandC_profOp (hR : R ≠ 1) : lpBandC (n := n) R = profOp bandProfile R := by
  ext a k
  rw [lpBandC_apply, profOp_apply, bandProfile, lpBandSym, lpBandRoot, ite_eq_right hR]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
