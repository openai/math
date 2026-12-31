module

public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
public import OAI.NumberTheory.Langlands.Explicit.ExpSeries

import OAI.Analysis.Langlands.LaplaceDecay
import OAI.Analysis.Langlands.LaplaceInterpolation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Distributions given by a spectral series
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.Explicit

open Analysis.Langlands

/-- Absolute summability with a polynomial weight. -/
def SpectralWeight (w : ℝ → ℂ) : Prop :=
  ∃ n : ℕ, Summable (fun t ↦ ‖w t‖ / (1 + |t|)^n)

/-- Spectral contribution. -/
def spectralTerm (w : ℝ → ℂ) (f : ℝ → ℂ) : ℂ :=
  ∑' t, w t * angFT f t

lemma spectralTerm_const_mul (w : ℝ → ℂ) (c : ℂ) (f : ℝ → ℂ) :
    spectralTerm w (fun x ↦ c * f x) = c * spectralTerm w f := by
  simp [spectralTerm, angFT_const_mul, mul_left_comm _ c, tsum_mul_left]

lemma spectralTerm_translate (w : ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) :
    spectralTerm w (fun y ↦ f (y-x)) = expSeries (fun t ↦ w t * angFT f t) x := by
  simp [spectralTerm, expSeries, angFT_comp_sub_right, phase, mul_left_comm]

namespace SpectralWeight

variable {w : ℝ → ℂ}

lemma countable_support (h : SpectralWeight w) : (Function.support w).Countable := by
  obtain ⟨n,hn⟩ := h
  exact hn.countable_support.mono fun t ht ↦ div_ne_zero (mt norm_eq_zero.mp ht) (by positivity)

variable {f g : ℝ → ℂ}

lemma summable (h : SpectralWeight w) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Summable (fun t ↦ w t * angFT f t) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨C,hC⟩ := laplace_decay_of_compact (n := n) (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hc 0 0
  apply (hn.mul_right C).of_norm_bounded
  intro t
  rw [norm_mul]
  have ht : (1 + |t|)^n * ‖angFT f t‖ ≤ C := by
    simpa [angFT] using hC (I*t) (by simp)
  calc
    _ = (‖w t‖ / (1+|t|)^n) * ((1+|t|)^n * ‖angFT f t‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

lemma spectralTerm_add (h : SpectralWeight w)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) :
    spectralTerm w (fun x ↦ f x + g x) = spectralTerm w f + spectralTerm w g := by
  simp only [spectralTerm, angFT_add (hf.continuous.integrable_of_hasCompactSupport hc)
    (hg.continuous.integrable_of_hasCompactSupport hd), mul_add]
  exact (h.summable hf hc).tsum_add (h.summable hg hd)

lemma uniformContinuous (h : SpectralWeight w)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    UniformContinuous (fun x ↦ spectralTerm w (fun y ↦ f (y-x))) := by
  simp_rw [spectralTerm_translate]
  exact expSeries.uniformContinuous (h.summable hf hc)

lemma ext (h : SpectralWeight w) {w' : ℝ → ℂ} (h' : SpectralWeight w')
    (e : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → spectralTerm w f = spectralTerm w' f) :
    w = w' := by
  funext t
  obtain ⟨f,hf,hc,_,he⟩ := exists_laplace_eq isOpen_univ univ_nonempty (I*t) 1
  have hx (x : ℝ) := e (fun y ↦ f (y-x)) (hf.comp (contDiff_id.sub contDiff_const))
    (hc.comp_homeomorph (Homeomorph.subRight x))
  simp only [spectralTerm_translate] at hx
  have hw := congrFun (expSeries.ext (h.summable hf hc) (h'.summable hf hc) (funext hx)) t
  simpa [angFT, he] using hw

end SpectralWeight

variable (p : Multiset (ℂ × ℂ)) {f g : ℝ → ℂ}

lemma polarTerm_add (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hd : HasCompactSupport g) :
    polarTerm p (fun x ↦ f x + g x) = polarTerm p f + polarTerm p g := by
  simp only [polarTerm, laplace_add (laplaceIntegrable_of_compact hf hc _)
    (laplaceIntegrable_of_compact hg hd _), mul_add, Multiset.sum_map_add]

lemma polarTerm_const_mul (c : ℂ) :
    polarTerm p (fun x ↦ c * f x) = c * polarTerm p f := by
  simp only [polarTerm, laplace_const_mul, mul_left_comm _ c, Multiset.sum_map_mul_left]

lemma isSpectral_iff {E} : IsSpectral E ↔
    (∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
      E f = star (E (fun x ↦ star (f (-x))))) ∧
    ∃ p w, SpectralWeight w ∧
      ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → E f = polarTerm p f + spectralTerm w f :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsSpectral

variable {E : (ℝ → ℂ) → ℂ} (h : IsSpectral E)
include h

lemma add (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) :
    E (fun x ↦ f x + g x) = E f + E g := by
  obtain ⟨p,w,hw,e⟩ := (isSpectral_iff.mp h).2
  rw [e _ (hf.add hg) (hc.add hd), e f hf hc, e g hg hd,
    hw.spectralTerm_add hf hc hg hd, polarTerm_add _ hf.continuous hc hg.continuous hd]
  ring

lemma const_mul (c : ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    E (fun x ↦ c * f x) = c * E f := by
  obtain ⟨p,w,_,e⟩ := (isSpectral_iff.mp h).2
  rw [e _ (contDiff_const.mul hf) hc.mul_left, e _ hf hc,
    spectralTerm_const_mul, polarTerm_const_mul, mul_add]

end IsSpectral

end OAI.NumberTheory.Langlands.Explicit
