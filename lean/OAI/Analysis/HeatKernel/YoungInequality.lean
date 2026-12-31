module

import OAI.MeasureTheory.Integral.IntegralLpNorm

public import OAI.Analysis.NormEstimates.ScopedInstances
public import Mathlib.Analysis.Convolution

/-! # Young's convolution inequality

Used repeatedly for the Stokes and heat kernels. We prove the general
inequality here for reuse, and bundle convolution as a bounded bilinear map.

* `eLpNorm_lconvolution_le`: lower convolution (nonnegative functions).
* `eLpNorm_convolution_le`, `memLp_convolution`, `ae_convolution_exists`:
  ordinary (Bochner) convolution.
* `convolutionLp`: bounded bilinear map `Lʳ × Lᵖ → Lᑫ`.
* `convolutionPointLp`: pointwise version (for conjugate exponents).

We work on a commutative group with a translation- and inversion-invariant
s-finite measure. The proof on nonnegative functions is via Hölder and
the integral formula for convolution.
-/

open OAI.Analysis.NormEstimates OAI.MeasureTheory.Integral

namespace OAI.Analysis

public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ENNReal

namespace HeatKernel

open scoped FastNormed

/-- Continuous bilinear maps. Abbreviation to keep elaboration costs
down, especially in section variables. -/
abbrev CBilin (𝕜 E F H : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] :=
  E →L[𝕜] F →L[𝕜] H

variable {p r q : ℝ≥0∞}

/-- Exponents for Young's inequality `Lʳ * Lᵖ → Lᑫ`. -/
structure YoungTriple (r p q : ℝ≥0∞) : Prop where
  le_left : 1 ≤ r
  le_right : 1 ≤ p
  le_out : 1 ≤ q
  add : r⁻¹ + p⁻¹ = 1 + q⁻¹

namespace YoungTriple

theorem symm (h : YoungTriple r p q) : YoungTriple p r q :=
  ⟨h.le_right, h.le_left, h.le_out, (add_comm ..).trans h.add⟩

theorem one (hp : 1 ≤ p) : YoungTriple 1 p p :=
  ⟨le_rfl, hp, hp, by simp⟩

theorem exists_left (hp : 1 ≤ p) (hpq : p ≤ q) : ∃ r, YoungTriple r p q := by
  refine ⟨(1 + q⁻¹ - p⁻¹)⁻¹, ?_, hp, hp.trans hpq, ?_⟩
  · rw [← ENNReal.inv_le_one, inv_inv, tsub_le_iff_right]
    exact add_le_add le_rfl (ENNReal.inv_le_inv.mpr hpq)
  · rw [inv_inv, tsub_add_cancel_of_le]
    exact (ENNReal.inv_le_one.mpr hp).trans le_self_add

theorem left_le (h : YoungTriple r p q) : r ≤ q := by
  rw [← ENNReal.inv_le_inv, ← ENNReal.add_le_add_iff_right (a := 1) (by simp)]
  rw [add_comm q⁻¹, ← h.add]
  exact add_le_add le_rfl (ENNReal.inv_le_one.mpr h.le_right)

theorem right_le (h : YoungTriple r p q) : p ≤ q := h.symm.left_le

theorem holder (h : YoungTriple r p ∞) : ENNReal.HolderConjugate r p :=
  ⟨by simp [h.add]⟩

private theorem fin_inv {p : ℝ≥0∞} (hp : 1 ≤ p) : p⁻¹ ≠ ∞ :=
  ((ENNReal.inv_le_one.mpr hp).trans_lt ENNReal.one_lt_top).ne

theorem real_add (h : YoungTriple r p q) :
    r.toReal⁻¹ + p.toReal⁻¹ = 1 + q.toReal⁻¹ := by
  have he := congrArg ENNReal.toReal h.add
  rw [ENNReal.toReal_add (fin_inv h.le_left) (fin_inv h.le_right),
    ENNReal.toReal_add (by simp) (fin_inv h.le_out)] at he
  simpa using he

theorem real_left_le (h : YoungTriple r p q) : q.toReal⁻¹ ≤ r.toReal⁻¹ := by
  simp only [← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (fin_inv h.le_left) (ENNReal.inv_le_inv.mpr h.left_le)

end YoungTriple

namespace YoungAux

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

private theorem holder3 {F H K : G → ℝ≥0∞}
    (hf : AEMeasurable F μ) (hh : AEMeasurable H μ) (hk : AEMeasurable K μ)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    ∫⁻ x, F x ^ a * H x ^ b * K x ^ c ∂μ ≤
      (∫⁻ x, F x ∂μ) ^ a * (∫⁻ x, H x ∂μ) ^ b * (∫⁻ x, K x ∂μ) ^ c := by
  have hm : ∀ i, AEMeasurable (![F, H, K] i) μ := by
    intro i; fin_cases i <;> assumption
  simpa [Fin.prod_univ_three] using
    ENNReal.lintegral_prod_norm_pow_le Finset.univ (p := ![a, b, c])
      (fun i _ => hm i) (by simpa [Fin.sum_univ_three]) (by intro i _; fin_cases i <;> assumption)

/- We use majorants of the form a * F^(1/p), allowing a uniform proof even
if an exponent is ∞. -/
private theorem exists_factor {f : G → ℝ≥0∞} (hf : AEMeasurable f μ) (hp : 1 ≤ p) :
    ∃ (a : ℝ≥0∞) (F : G → ℝ≥0∞), AEMeasurable F μ ∧
      (∀ᵐ x ∂μ, f x ≤ a * F x ^ p.toReal⁻¹) ∧
      a * (∫⁻ x, F x ∂μ) ^ p.toReal⁻¹ = eLpNorm f p μ := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · refine ⟨eLpNorm f ∞ μ, f, hf, ?_, by simp⟩
    simpa [eLpNorm_exponent_top hf.aestronglyMeasurable] using! (ae_le_eLpNormEssSup
      (μ := μ) (f := f))
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hpr := (ENNReal.toReal_pos hp0 hp').ne'
  refine ⟨1, _, hf.pow_const p.toReal, Eventually.of_forall ?_, ?_⟩
  · intro x; simp [← ENNReal.rpow_mul, hpr]
  · simp [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hf.aestronglyMeasurable, one_div]

private theorem le_factor {f F : G → ℝ≥0∞} {a : ℝ≥0∞}
    (hp : 1 ≤ p) (hF : AEMeasurable F μ) (h : ∀ x, f x ≤ a * F x ^ p.toReal⁻¹) :
    integralLpNorm f p μ ≤ a * (∫⁻ x, F x ∂μ) ^ p.toReal⁻¹ := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · rw [integralLpNorm_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun x => by simpa using h x)
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hpr := (ENNReal.toReal_pos hp0 hp').ne'
  calc
    _ ≤ a * eLpNorm' (fun x => F x ^ p.toReal⁻¹) p.toReal μ := by
      rw [integralLpNorm_finite hp0 hp']
      exact eLpNorm'_le_mul_eLpNorm'_of_ae_le_mul
        (hF.pow_const _).aestronglyMeasurable
        (.of_forall fun x => by simpa using h x) (ENNReal.toReal_pos hp0 hp')
    _ = _ := by
      simp [eLpNorm', ← ENNReal.rpow_mul, hpr, one_div]

private theorem factor_identity (hr : 0 ≤ r.toReal⁻¹ - q.toReal⁻¹)
    (hp : 0 ≤ p.toReal⁻¹ - q.toReal⁻¹) (a b F H : ℝ≥0∞) :
    a * F ^ r.toReal⁻¹ * (b * H ^ p.toReal⁻¹) =
      a * b * (F ^ (r.toReal⁻¹ - q.toReal⁻¹) * H ^ (p.toReal⁻¹ - q.toReal⁻¹)
        * (F * H) ^ q.toReal⁻¹) := by
  have hq : 0 ≤ q.toReal⁻¹ := by positivity
  have h (X : ℝ≥0∞) (s : ℝ) (hs : 0 ≤ s - q.toReal⁻¹) :
      X ^ s = X ^ (s - q.toReal⁻¹) * X ^ q.toReal⁻¹ := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hs hq, sub_add_cancel]
  rw [h F _ hr, h H _ hp, ENNReal.mul_rpow_of_nonneg _ _ hq]
  ac_rfl

private theorem product_bound (h : YoungTriple r p q)
    {f g F H : G → ℝ≥0∞} (hF : AEMeasurable F μ) (hH : AEMeasurable H μ) {a b : ℝ≥0∞}
    (hf : ∀ᵐ x ∂μ, f x ≤ a * F x ^ r.toReal⁻¹)
    (hg : ∀ᵐ x ∂μ, g x ≤ b * H x ^ p.toReal⁻¹) :
    ∫⁻ x, f x * g x ∂μ ≤
      a * b * ((∫⁻ x, F x ∂μ) ^ (r.toReal⁻¹ - q.toReal⁻¹) *
        (∫⁻ x, H x ∂μ) ^ (p.toReal⁻¹ - q.toReal⁻¹) * (∫⁻ x, F x * H x ∂μ) ^ q.toReal⁻¹) := by
  let u := r.toReal⁻¹ - q.toReal⁻¹
  let v := p.toReal⁻¹ - q.toReal⁻¹
  have hu : 0 ≤ u := sub_nonneg.mpr h.real_left_le
  have hv : 0 ≤ v := sub_nonneg.mpr h.symm.real_left_le
  have hs : u + v + q.toReal⁻¹ = 1 := by unfold u v; linarith only [h.real_add]
  calc
    _ ≤ ∫⁻ x, a * b * (F x ^ u * H x ^ v * (F x * H x) ^ q.toReal⁻¹) ∂μ :=
      lintegral_mono_ae <| by
        filter_upwards [hf, hg] with x h₁ h₂
        exact (mul_le_mul' h₁ h₂).trans_eq (factor_identity hu hv ..)
    _ ≤ _ := by
      rw [lintegral_const_mul'' _ (by fun_prop)]
      exact mul_le_mul_right (holder3 hF hH (hF.mul hH) hu hv (by positivity) hs) _

end YoungAux

open YoungAux

theorem lintegral_lconvolution {G : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [μ.IsAddLeftInvariant] [SFinite μ]
    {f g : G → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, lconvolution f g μ x ∂μ = (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
  have h := congrFun
    (lconvolution_assoc₀ hf hg (k := fun _ => 1) aemeasurable_const).symm 0
  simpa only [lconvolution_def, mul_one, lintegral_mul_const'' _ hf] using h

theorem lconvolution_eq {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    {μ : Measure G} (f g : G → ℝ≥0∞) (x : G) :
    lconvolution f g μ x = ∫⁻ y, f y * g (x - y) ∂μ := by
  simp_rw [lconvolution_def, sub_eq_add_neg, add_comm x]

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [SFinite μ]

section Lower
variable {f g : G → ℝ≥0∞}

private theorem exists_factor_lconvolution (h : YoungTriple r p q)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∃ (c : ℝ≥0∞) (K : G → ℝ≥0∞), AEMeasurable K μ ∧
      (∀ x, lconvolution f g μ x ≤ c * K x ^ q.toReal⁻¹) ∧
      c * (∫⁻ x, K x ∂μ) ^ q.toReal⁻¹ = eLpNorm f r μ * eLpNorm g p μ := by
  obtain ⟨a, F, hF, hf', nf⟩ := exists_factor hf h.le_left
  obtain ⟨b, H, hH, hg', ng⟩ := exists_factor hg h.le_right
  refine ⟨a * b * ((∫⁻ x, F x ∂μ) ^ (r.toReal⁻¹ - q.toReal⁻¹) *
    (∫⁻ x, H x ∂μ) ^ (p.toReal⁻¹ - q.toReal⁻¹)), _,
    aemeasurable_lconvolution hF hH, ?_, ?_⟩
  · intro x
    have hp := (μ.measurePreserving_sub_left x).quasiMeasurePreserving
    have hm : AEMeasurable (fun y => H (x - y)) μ := hH.comp_quasiMeasurePreserving hp
    have hb := product_bound (g := fun y => g (x - y)) h hF hm hf' (hp.ae hg')
    rw [lintegral_sub_left_eq_self] at hb
    rw [lconvolution_eq, lconvolution_eq, mul_assoc (a * b)]
    exact hb
  · rw [lintegral_lconvolution hF hH, ← nf, ← ng, mul_assoc (a * b)]
    exact (factor_identity (sub_nonneg.mpr h.real_left_le)
      (sub_nonneg.mpr h.symm.real_left_le) ..).symm

theorem eLpNorm_lconvolution_le (h : YoungTriple r p q)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    eLpNorm (lconvolution f g μ) q μ ≤ eLpNorm f r μ * eLpNorm g p μ := by
  obtain ⟨_, _, hK, hb, hn⟩ := exists_factor_lconvolution h hf hg
  rw [← integralLpNorm_eq (aemeasurable_lconvolution hf hg).aestronglyMeasurable]
  exact (le_factor h.le_out hK hb).trans_eq hn

theorem YoungTriple.ofHolder (h : ENNReal.HolderConjugate r p) : YoungTriple r p ∞ := by
  have hs := h.symm
  refine ⟨ENNReal.HolderConjugate.one_le r p, ENNReal.HolderConjugate.one_le p r,
    le_top, ?_⟩
  simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv r p 1

theorem lconvolution_holder (h : ENNReal.HolderConjugate r p)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (x : G) :
    lconvolution f g μ x ≤ eLpNorm f r μ * eLpNorm g p μ := by
  obtain ⟨_, _, _, hb, hn⟩ := exists_factor_lconvolution (.ofHolder h) hf hg
  rw [← hn]
  simpa using hb x

end Lower

variable {𝕜 E F H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  (L : CBilin 𝕜 E F H) {f : G → E} {g : G → F}

omit [MeasurableAdd₂ G] [MeasurableNeg G] [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant] [SFinite μ] in
theorem lintegral_enorm_convolution_le (f : G → E) (g : G → F) (x : G) :
    ∫⁻ y, ‖L (f y) (g (x - y))‖ₑ ∂μ ≤
      ‖L‖ₑ * lconvolution (fun y => ‖f y‖ₑ) (fun y => ‖g y‖ₑ) μ x := by
  rw [lconvolution_eq, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun y => ((L (f y)).le_opENorm _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (L.le_opENorm _) _

theorem convolution_exists_holder (h : ENNReal.HolderConjugate r p)
    (hf : MemLp f r μ) (hg : MemLp g p μ) :
    ConvolutionExists f g L μ := by
  intro x
  refine ⟨hf.aestronglyMeasurable.convolution_integrand_snd L hg.aestronglyMeasurable x, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (lintegral_enorm_convolution_le L f g x).trans_lt (ENNReal.mul_lt_top (by finiteness)
    ((lconvolution_holder h hf.aestronglyMeasurable.enorm
      hg.aestronglyMeasurable.enorm x).trans_lt ?_))
  simpa [eLpNorm_enorm f hf.aestronglyMeasurable, eLpNorm_enorm g hg.aestronglyMeasurable]
    using ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top

variable [NormedSpace ℝ H]

theorem convolution_holder (h : ENNReal.HolderConjugate r p)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (x : G) :
    ‖convolution f g L μ x‖ₑ ≤ ‖L‖ₑ * (eLpNorm f r μ * eLpNorm g p μ) := by
  rw [convolution_def]
  refine ((enorm_integral_le_lintegral_enorm _).trans
    (lintegral_enorm_convolution_le L f g x)).trans (mul_le_mul_right ?_ _)
  simpa [eLpNorm_enorm f hf, eLpNorm_enorm g hg] using lconvolution_holder h hf.enorm hg.enorm x

theorem eLpNorm_convolution_le (h : YoungTriple r p q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (convolution f g L μ) q μ ≤ ‖L‖ₑ * (eLpNorm f r μ * eLpNorm g p μ) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := ‖L‖₊) (f := convolution f g L μ)
    (g := lconvolution (fun y => ‖f y‖ₑ) (fun y => ‖g y‖ₑ) μ)
    (hf.convolution_integrand L hg).integral_prod_right' (.of_forall ?_) q).trans ?_
  · intro x
    rw [convolution_def]
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_enorm_convolution_le L f g x)
  · refine mul_le_mul_right ?_ _
    simpa [eLpNorm_enorm f hf, eLpNorm_enorm g hg] using eLpNorm_lconvolution_le h hf.enorm hg.enorm

theorem memLp_convolution (h : YoungTriple r p q)
    (hf : MemLp f r μ) (hg : MemLp g p μ) :
    MemLp (convolution f g L μ) q μ :=
  (eLpNorm_convolution_le L h hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top))

private theorem ae_fin {X : Type*} [MeasurableSpace X] {ν : Measure X} {u : X → ℝ≥0∞}
    (hu : AEMeasurable u ν) (hq : q ≠ 0) (hf : eLpNorm u q ν < ∞) :
    ∀ᵐ x ∂ν, u x < ∞ := by
  rcases eq_or_ne q ∞ with rfl | hq'
  · rw [eLpNorm_exponent_top hu.aestronglyMeasurable] at hf
    exact ae_le_eLpNormEssSup.mono fun x hx => hx.trans_lt hf
  · rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq hq' hu.aestronglyMeasurable] at hf
    filter_upwards [ae_lt_top' (hu.enorm.pow_const _) hf.ne] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hq hq')).mp hx

omit [NormedSpace ℝ H] in
theorem ae_convolution_exists (h : YoungTriple r p q)
    (hf : MemLp f r μ) (hg : MemLp g p μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L μ := by
  have hq := (zero_lt_one.trans_le h.le_out).ne'
  have ha := ae_fin
    (aemeasurable_lconvolution hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm) hq
    ((eLpNorm_lconvolution_le h hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm).trans_lt
      (by simpa [eLpNorm_enorm f hf.aestronglyMeasurable, eLpNorm_enorm g hg.aestronglyMeasurable]
    using ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top))
  filter_upwards [ha] with x hx
  exact ⟨hf.aestronglyMeasurable.convolution_integrand_snd L hg.aestronglyMeasurable x,
    (lintegral_enorm_convolution_le L f g x).trans_lt
      (ENNReal.mul_lt_top (by finiteness) hx)⟩

/-! ## Bundled convolution operators -/

section
omit [μ.IsNegInvariant]

private theorem add_left (f f' : Lp E r μ) (g : Lp F p μ) (x : G)
    (h : ConvolutionExistsAt f g x L μ) (h' : ConvolutionExistsAt f' g x L μ) :
    convolution (⇑(f + f')) g L μ x =
      convolution f g L μ x + convolution f' g L μ x := by
  rw [convolution_congr L (Lp.coeFn_add ..) (EventuallyEq.refl ..)]
  exact h.add_distrib h'

private theorem add_right (f : Lp E r μ) (g g' : Lp F p μ) (x : G)
    (h : ConvolutionExistsAt f g x L μ) (h' : ConvolutionExistsAt f g' x L μ) :
    convolution f (⇑(g + g')) L μ x =
      convolution f g L μ x + convolution f g' L μ x := by
  rw [convolution_congr L (EventuallyEq.refl ..) (Lp.coeFn_add ..)]
  exact h.distrib_add h'

end

variable [SMulCommClass ℝ 𝕜 H]

section
omit [μ.IsNegInvariant]

private theorem smul_left (c : 𝕜) (f : Lp E r μ) (g : Lp F p μ) :
    convolution (⇑(c • f)) g L μ = c • convolution f g L μ := by
  rw [convolution_congr L (Lp.coeFn_smul ..) (EventuallyEq.refl ..), smul_convolution]

private theorem smul_right (c : 𝕜) (f : Lp E r μ) (g : Lp F p μ) :
    convolution f (⇑(c • g)) L μ = c • convolution f g L μ := by
  rw [convolution_congr L (EventuallyEq.refl ..) (Lp.coeFn_smul ..), convolution_smul]

end

variable [Fact (1 ≤ r)] [Fact (1 ≤ p)]

private theorem norm_bound {A B C Z : Type*}
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B]
    [SeminormedAddCommGroup C] [SeminormedAddCommGroup Z]
    {a : A} {b : B} {c : C} {z : Z}
    (h : ‖z‖ₑ ≤ ‖a‖ₑ * (‖b‖ₑ * ‖c‖ₑ)) : ‖z‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
  simpa [← mul_assoc] using ENNReal.toReal_mono (by finiteness) h

/-- Pointwise convolution as a bounded bilinear map, for conjugate exponents. -/
def convolutionPointLp (h : ENNReal.HolderConjugate r p) (x : G) :
    CBilin 𝕜 (Lp E r μ) (Lp F p μ) H :=
  have e (f : Lp E r μ) (g : Lp F p μ) := convolution_exists_holder L h (Lp.memLp f) (Lp.memLp g) x
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun (f : Lp E r μ) (g : Lp F p μ) => convolution f g L μ x)
      (fun f f' g => add_left L f f' g x (e f g) (e f' g))
      (fun c f g => congrFun (smul_left L c f g) x)
      (fun f g g' => add_right L f g g' x (e f g) (e f g'))
      (fun c f g => congrFun (smul_right L c f g) x))
    ‖L‖ (fun f g => norm_bound (by
      rw [Lp.enorm_def, Lp.enorm_def]
      exact convolution_holder L h (Lp.memLp f).aestronglyMeasurable
        (Lp.memLp g).aestronglyMeasurable x))

theorem convolutionPointLp_apply (h : ENNReal.HolderConjugate r p) (x : G)
    (f : Lp E r μ) (g : Lp F p μ) :
    convolutionPointLp L h x f g = convolution f g L μ x := by
  unfold convolutionPointLp
  rfl

variable [Fact (1 ≤ q)]

private def convolutionLinear (h : YoungTriple r p q) : Lp E r μ →ₗ[𝕜] Lp F p μ →ₗ[𝕜] Lp H q μ := by
  let C (f : Lp E r μ) (g : Lp F p μ) := (memLp_convolution L h (Lp.memLp f) (Lp.memLp g)).toLp _
  have co (f : Lp E r μ) (g : Lp F p μ) : C f g =ᵐ[μ] convolution f g L μ := MemLp.coeFn_toLp _
  have e (f : Lp E r μ) (g : Lp F p μ) := ae_convolution_exists L h (Lp.memLp f) (Lp.memLp g)
  refine LinearMap.mk₂ 𝕜 C ?_ ?_ ?_ ?_
  · intro f f' g
    refine Lp.ext ((co _ _).trans (EventuallyEq.trans ?_
      ((Lp.coeFn_add ..).trans ((co f g).add (co f' g))).symm))
    filter_upwards [e f g, e f' g] with x hx hx'
    exact add_left L f f' g x hx hx'
  · intro c f g
    refine Lp.ext ((co _ _).trans ?_)
    rw [smul_left]
    exact ((Lp.coeFn_smul ..).trans ((co f g).const_smul c)).symm
  · intro f g g'
    refine Lp.ext ((co _ _).trans (EventuallyEq.trans ?_
      ((Lp.coeFn_add ..).trans ((co f g).add (co f g'))).symm))
    filter_upwards [e f g, e f g'] with x hx hx'
    exact add_right L f g g' x hx hx'
  · intro c f g
    refine Lp.ext ((co _ _).trans ?_)
    rw [smul_right]
    exact ((Lp.coeFn_smul ..).trans ((co f g).const_smul c)).symm

private theorem convolutionLinear_bound (h : YoungTriple r p q) (f : Lp E r μ) (g : Lp F p μ) :
    ‖convolutionLinear L h f g‖ ≤ ‖L‖ * ‖f‖ * ‖g‖ := by
  apply norm_bound
  rw [Lp.enorm_def, Lp.enorm_def, Lp.enorm_def]
  refine le_trans (eLpNorm_congr_ae
    (memLp_convolution L h (Lp.memLp f) (Lp.memLp g)).coeFn_toLp).le ?_
  exact eLpNorm_convolution_le L h (Lp.memLp f).aestronglyMeasurable (Lp.memLp g).aestronglyMeasurable

/-- Young convolution as a bounded bilinear map. -/
def convolutionLp (h : YoungTriple r p q) :
    CBilin 𝕜 (Lp E r μ) (Lp F p μ) (Lp H q μ) :=
  LinearMap.mkContinuous₂ (convolutionLinear L h) ‖L‖ (convolutionLinear_bound L h)

theorem convolutionLp_ae (h : YoungTriple r p q) (f : Lp E r μ) (g : Lp F p μ) :
    convolutionLp L h f g =ᵐ[μ] convolution f g L μ :=
  (memLp_convolution L h (Lp.memLp f) (Lp.memLp g)).coeFn_toLp

theorem norm_convolutionLp_le (h : YoungTriple r p q) :
    ‖convolutionLp (μ := μ) L h‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg L) (convolutionLinear_bound L h)

end HeatKernel

end

end OAI.Analysis
