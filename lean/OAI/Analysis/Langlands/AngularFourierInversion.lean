module

public import OAI.Analysis.Langlands.FourierBasic
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Angular Fourier inversion
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Filter
open scoped FourierTransform Topology

variable {f : ℝ → E}

private lemma twoPi_pos : 0 < 2 * π := by positivity

lemma fourier_eq_angFT (f : ℝ → E) (t : ℝ) :
    𝓕 f t = angFT f (-(2 * π) * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul, angFT_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have h : ↑(-2 * π * x * t) * I = I * ↑(-(2 * π) * t) * x := by push_cast; ring
  exact congrArg (fun z ↦ exp z • f x) h

lemma fourierInv_eq_angFT (f : ℝ → E) (t : ℝ) :
    𝓕⁻ f t = angFT f (2 * π * t) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_eq_angFT, neg_mul_neg]

lemma angFT_eq_fourier (f : ℝ → E) (t : ℝ) :
    angFT f t = 𝓕 f ((-(2 * π))⁻¹ * t) := by
  rw [fourier_eq_angFT, mul_inv_cancel_left₀ (neg_ne_zero.mpr twoPi_pos.ne')]

lemma angFT_eq_fourierInv (f : ℝ → E) (t : ℝ) :
    angFT f t = 𝓕⁻ f ((2 * π)⁻¹ * t) := by
  rw [fourierInv_eq_angFT, mul_inv_cancel_left₀ twoPi_pos.ne']

lemma angFT_of_not_integrable (hf : ¬ Integrable f) : angFT f = 0 := by
  ext t
  apply integral_undef
  exact (laplaceIntegrable_I_mul t).not.mpr hf

@[fun_prop] lemma continuous_angFT (f : ℝ → E) : Continuous (angFT f) := by
  by_cases h : Integrable f
  · have hc : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ h
    rw [funext (angFT_eq_fourier f)]
    exact hc.comp (continuous_const.mul continuous_id)
  · rw [angFT_of_not_integrable h]
    exact continuous_const

lemma tendsto_angFT (f : ℝ → E) : Tendsto (angFT f) (cocompact ℝ) (𝓝 0) := by
  rw [funext (angFT_eq_fourier f)]
  exact (Real.zero_at_infty_fourier f).comp
    (tendsto_cocompact_mul_left₀ (inv_ne_zero (neg_ne_zero.mpr twoPi_pos.ne')))

lemma integrable_fourier_iff : Integrable (𝓕 f) ↔ Integrable (angFT f) := by
  rw [funext (fourier_eq_angFT f)]
  exact integrable_comp_mul_left_iff _ (neg_ne_zero.mpr twoPi_pos.ne')

lemma angFT_angFT_eq (f : ℝ → E) (x : ℝ) :
    angFT (angFT f) x = (2 * π) • 𝓕⁻ (𝓕 f) (-x) := by
  rw [fourierInv_eq_angFT, funext (fourier_eq_angFT f),
    angFT_comp_mul_left (neg_ne_zero.mpr twoPi_pos.ne'), abs_neg, abs_of_pos twoPi_pos,
    smul_inv_smul₀ twoPi_pos.ne', div_neg, mul_div_cancel_left₀ _ twoPi_pos.ne', neg_neg]

variable [CompleteSpace E]

/-- Angular Fourier inversion at a point of continuity. -/
lemma angFT_inversion (hf : Integrable f) (h' : Integrable (angFT f))
    {x : ℝ} (hx : ContinuousAt f x) :
    angFT (angFT f) (-x) = (2 * π) • f x := by
  rw [angFT_angFT_eq, neg_neg, hf.fourierInv_fourier_eq (integrable_fourier_iff.mpr h') hx]

/-- Uniqueness of an integrable function at its continuity points. -/
lemma eq_of_angFT_eq {g : ℝ → E} (hf : Integrable f) (hg : Integrable g)
    (he : angFT f = angFT g) {x : ℝ} (hfx : ContinuousAt f x) (hgx : ContinuousAt g x) :
    f x = g x := by
  have hz : angFT (fun y ↦ f y - g y) = fun _ ↦ 0 := by
    ext t
    rw [angFT_sub hf hg, he, sub_self]
  change angFT (f - g) = _ at hz
  have h := angFT_inversion (hf.sub hg) (by rw [hz]; exact integrable_zero ..) (hfx.sub hgx)
  rw [hz, angFT_zero_left, eq_comm, smul_eq_zero] at h
  exact sub_eq_zero.mp (h.resolve_left twoPi_pos.ne')

end OAI.Analysis.Langlands
