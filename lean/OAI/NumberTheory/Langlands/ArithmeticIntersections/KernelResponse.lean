module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseFT
import OAI.NumberTheory.Langlands.PolyDensity
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.Analysis.Langlands.AngularFourierInversion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import OAI.Analysis.Langlands.LaplaceConvolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Frequency response to a time kernel

Gives the extension principle: any representing measure retains the representation
formula for continuous compactly supported tests whose transform belongs to L¹ of both
pieces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory Complex Filter Convolution
open scoped Real ContDiff

def freqIntegral (μ : Measure ℝ) (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t, exp (I*t*x) * F t ∂μ

def kernelResponse (μ : Measure ℝ) (r : ℝ → ℝ) (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  freqIntegral μ F x - freqIntegral volume (fun t => F t * r t) x

variable {μ : Measure ℝ} {r : ℝ → ℝ} {F g : ℝ → ℂ}

lemma freqIntegral_bound (μ : Measure ℝ) (F : ℝ → ℂ) (x : ℝ) :
    ‖freqIntegral μ F x‖ ≤ ∫ t, ‖F t‖ ∂μ := by
  simpa [freqIntegral,norm_exp] using
    norm_integral_le_integral_norm (μ := μ) (fun t : ℝ => exp (I*t*x)*F t)

lemma freqIntegral_continuous (h : Integrable F μ) : Continuous (freqIntegral μ F) := by
  refine continuous_of_dominated
    (fun _ => AEStronglyMeasurable.mul (by fun_prop) h.aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => by simp [norm_exp]) h.norm
    (Eventually.of_forall fun _ => by fun_prop)

lemma freqIntegral_integrable (h : Integrable F μ) (hg : Integrable g) :
    Integrable (fun x => g x * freqIntegral μ F x) :=
  hg.mul_bdd (freqIntegral_continuous h).aestronglyMeasurable
    (Eventually.of_forall (freqIntegral_bound μ F))

lemma freqIntegral_test [SFinite μ] (h : Integrable F μ) (hg : Integrable g) :
    (∫ x, g x * freqIntegral μ F x) = ∫ t, angFT g t * F t ∂μ := by
  let f (x t : ℝ) := g x * (exp (I*t*x) * F t)
  have hi : Integrable (Function.uncurry f) (volume.prod μ) := by
    refine (hg.norm.mul_prod h.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact hg.aestronglyMeasurable.comp_fst.mul <|
        AEStronglyMeasurable.mul (by fun_prop) h.aestronglyMeasurable.comp_snd
    · simp [Function.uncurry,f,norm_exp]
  simp only [freqIntegral, ← integral_const_mul]
  change (∫ x, ∫ t, f x t ∂μ) = _
  rw [integral_integral_swap hi]
  simp [angFT, laplace, ← integral_mul_const, f, mul_assoc, mul_left_comm]

lemma kernelResponse_bound (μ : Measure ℝ) (r : ℝ → ℝ) (F : ℝ → ℂ) :
    ∃ C, ∀ x, ‖kernelResponse μ r F x‖ ≤ C :=
  ⟨_, fun _ => (norm_sub_le ..).trans
    (add_le_add (freqIntegral_bound ..) (freqIntegral_bound ..))⟩

lemma kernelResponse_continuous (hi : Integrable F μ)
    (hr : Integrable (fun t => F t * r t)) : Continuous (kernelResponse μ r F) :=
  (freqIntegral_continuous hi).sub (freqIntegral_continuous hr)

lemma kernelResponse_test [SFinite μ] (hi : Integrable F μ)
    (hr : Integrable (fun t => F t * r t)) (hg : Integrable g) :
    (∫ x, g x * kernelResponse μ r F x) =
      (∫ t, angFT g t * F t ∂μ) - (∫ t, angFT g t * F t * r t) := by
  simp_rw [kernelResponse, mul_sub]
  rw [integral_sub (freqIntegral_integrable hi hg) (freqIntegral_integrable hr hg),
    freqIntegral_test hi hg, freqIntegral_test hr hg]
  simp only [mul_assoc]

lemma kernelResponse_zero (μ : Measure ℝ) (r : ℝ → ℝ) (F : ℝ → ℂ) :
    kernelResponse μ r F 0 = (∫ t, F t ∂μ) - ∫ t, F t * r t := by
  simp [kernelResponse, freqIntegral]

variable {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ} {f : ℝ → ℂ}

local notation "B" => ContinuousLinearMap.mul ℂ ℂ

lemma RepresentsKernel.response [SFinite μ] (h : RepresentsKernel S a b μ r)
    (hc : Continuous f) (hk : HasCompactSupport f)
    (hi : Integrable (angFT f) μ) (hr : Integrable (fun t => angFT f t * r t)) :
    kernelResponse μ r (angFT f) =
      fun x => 2 * (π : ℝ) * kConv S a b (fun y => f (-y)) x := by
  let v y := f (-y)
  have hv : Continuous v := hc.comp continuous_neg
  have hs : HasCompactSupport v := hk.comp_homeomorph (Homeomorph.neg _)
  have h1 := kernelResponse_continuous hi hr
  have h2 : Continuous (fun x => 2 * (π : ℝ) * kConv S a b v x) :=
    continuous_const.mul (kConv_continuous _ _ _ hv hs)
  refine Measure.eq_of_ae_eq (μ := volume)
    (ae_eq_of_integral_contDiff_smul_eq h1.locallyIntegrable h2.locallyIntegrable ?_) h1 h2
  intro w wd wk
  let g x := (w x : ℂ)
  have gd : ContDiff ℝ ∞ g := ofRealCLM.contDiff.comp wd
  have gk : HasCompactSupport g := wk.comp_left (g := ofReal) ofReal_zero
  have gi := gd.continuous.integrable_of_hasCompactSupport gk (μ := volume)
  have hd : ContDiff ℝ ∞ (g ⋆[B] f) :=
    gk.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) gd hc.locallyIntegrable
  have e := h _ hd (gk.convolution _ hk)
  have kv := timeKernel_convolution S a b gd.continuous gk hv hs
  rw [show (fun x => v (-x)) = f by ext; simp [v]] at kv
  simp_rw [kv, angFT_mul_convolution gi (hc.integrable_of_hasCompactSupport hk)] at e
  simp_rw [real_smul, mul_left_comm (w _ : ℂ) (2 * (π : ℝ)), integral_const_mul]
  exact (kernelResponse_test hi hr gi).trans e

lemma RepresentsKernel.extended [SFinite μ] (h : RepresentsKernel S a b μ r)
    (hc : Continuous f) (hk : HasCompactSupport f)
    (hi : Integrable (angFT f) μ) (hr : Integrable (fun t => angFT f t * r t)) :
    (∫ t, angFT f t ∂μ) - (∫ t, angFT f t * r t) = 2 * (π : ℝ) * timeKernel S a b f := by
  simpa [kernelResponse_zero,kConv] using congrFun (h.response hc hk hi hr) 0

namespace IsSpectralPair

lemma decay_integrable (h : IsSpectralPair S a b μ r) (hm : Measurable F)
    (hd : ∃ C, ∀ t, (1+t^2)*‖F t‖ ≤ C) :
    Integrable F μ ∧ Integrable (fun t => F t * r t) := by
  obtain ⟨C,hC⟩ := hd
  have hi (m : Measure ℝ) (hu : HasUnitBound m (fun t => Real.log (2 + |t|))) : Integrable F m := by
    refine integrable_of_power_decay (n := 2) (C := 2*C) hm.aestronglyMeasurable
      (hu.integrable_neg_rpow_log (by norm_num)) (fun t => ?_)
    calc
      _ ≤ (2*(1+t^2))*‖F t‖ := mul_le_mul_of_nonneg_right
        (by nlinarith [sq_abs t,sq_nonneg (1-|t|)]) (norm_nonneg _)
      _ ≤ 2*C := by rw [mul_assoc]; gcongr; exact hC t
  refine ⟨hi _ h.growth, ?_⟩
  obtain ⟨D,hD⟩ := h.log_bound
  have hr := h.smooth.continuous.measurable
  have hi' := (integrable_weightMeasure (show Measurable (fun t => |r t|) by fun_prop) (fun _ => abs_nonneg _)).mp
    (hi _ (hasUnitBound_weight_log D hD))
  refine hi'.mono (by fun_prop) (Eventually.of_forall fun t => ?_)
  simp [mul_comm]

lemma extended (h : IsSpectralPair S a b μ r)
    (hc : Continuous f) (hk : HasCompactSupport f)
    (hd : ∃ C, ∀ t, (1+t^2)*‖angFT f t‖ ≤ C) :
    (∫ t, angFT f t ∂μ) - (∫ t, angFT f t * r t) = 2 * (π : ℝ) * timeKernel S a b f := by
  have := h.growth.isLocallyFiniteMeasure
  obtain ⟨hi,hr⟩ := h.decay_integrable (continuous_angFT f).measurable hd
  exact h.represents.extended hc hk hi hr

variable {p u : ℝ}

lemma pulse_response (h : IsSpectralPair S a b μ r) (hp : 0 < p) (hu : 0 < u) (x : ℝ) :
    kernelResponse μ r (fun t => (pulsePower p u t : ℂ)) x =
      2 * (π : ℝ) * pulseK S a b p u x := by
  let f y := (pulseCorr p u y : ℂ)
  have he : angFT f = fun t => (pulsePower p u t : ℂ) := funext (angFT_pulseCorr p u)
  have := h.growth.isLocallyFiniteMeasure
  obtain ⟨C,-,hC⟩ := pulsePower_upper hp hu
  obtain ⟨hi,hr⟩ := h.decay_integrable (continuous_angFT f).measurable ⟨C, fun t => by
    simpa [he,abs_of_nonneg (pulsePower_nonneg ..)] using hC t⟩
  have hc : Continuous f := by unfold f; fun_prop
  rw [← he, h.represents.response hc (pulseCorr_hasCompactSupportC ..) hi hr]
  simp [f,pulseK_eq,pulseCorr_neg]

lemma pulseK_bounded (h : IsSpectralPair S a b μ r) (hp : 0 < p) (hu : 0 < u) :
    ∃ C, ∀ x, ‖pulseK S a b p u x‖ ≤ C := by
  obtain ⟨C,hC⟩ := kernelResponse_bound μ r (fun t => (pulsePower p u t : ℂ))
  refine ⟨C/(2*π), fun x => (le_div_iff₀' (by positivity)).mpr ?_⟩
  simpa [h.pulse_response hp hu, abs_of_pos Real.pi_pos] using hC x

end IsSpectralPair
end OAI.NumberTheory.Langlands.ArithmeticIntersections
