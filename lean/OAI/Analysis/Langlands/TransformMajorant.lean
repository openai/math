module

public import OAI.Analysis.Langlands.FourierDefs
import OAI.Analysis.Langlands.LaplaceConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A positive transform majorant
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open Complex Function MeasureTheory
open scoped ComplexConjugate ContDiff

/-- A smooth bump whose Fourier transform majorizes the unit interval indicator.
Obtained by convolving a narrow even bump of integral 2 with itself. -/
lemma exists_angFT_bump {r : ℝ} (hr : 0 < r) :
    ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ x ∈ support h, |x| < r) ∧
      (∀ t, 0 ≤ (angFT h t).re ∧ (angFT h t).im = 0) ∧
      (∀ t, |t| ≤ 1 → 1 ≤ (angFT h t).re) := by
  let u := min (r / 2) 1
  have hu : 0 < u := by unfold u; positivity
  let b : ContDiffBump (0 : ℝ) := ⟨u / 2, u, by linarith, by linarith⟩
  let f : ℝ → ℂ := fun x ↦ ↑(b.normed volume x * 2)
  have hc : HasCompactSupport f :=
    b.hasCompactSupport_normed.comp_left (g := fun s : ℝ ↦ ((s * 2 : ℝ) : ℂ)) (by simp)
  have hd : ContDiff ℝ ∞ f := by
    exact ofRealCLM.contDiff.comp (b.contDiff_normed.mul contDiff_const)
  have hs {x} (hx : b.normed volume x ≠ 0) : |x| < u := by
    rw [← Real.norm_eq_abs, ← dist_zero_right, ← Metric.mem_ball]
    change x ∈ Metric.ball 0 b.rOut
    rwa [← b.support_normed_eq (μ := volume)]
  have hi := hd.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  let h := convolution f f (ContinuousLinearMap.mul ℂ ℂ) volume
  have ht (t : ℝ) : angFT h t = (‖angFT f t‖ : ℂ)^2 := by
    have hg : conj (angFT f t) = angFT f t := by
      simpa only [f, conj_ofReal, ← angFT_comp_neg, ContDiffBump.normed_neg] using
        (angFT_conj f t).symm
    rw [← mul_conj', hg]
    exact angFT_mul_convolution hi hi t
  refine ⟨h, hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    hi.locallyIntegrable hd, hc.convolution _ hc, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := support_convolution_subset _ hx
    simp only [mem_support, f, ofReal_eq_zero, mul_eq_zero, ne_eq] at hy hz
    refine (abs_add_le _ _).trans_lt ((add_lt_add (hs (not_or.mp hy).1)
      (hs (not_or.mp hz).1)).trans_le ?_)
    linarith [show u ≤ r / 2 from min_le_left ..]
  · intro t
    rw [ht, ← ofReal_pow, ofReal_re, ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩
  · intro t ht'
    rw [ht, ← ofReal_pow, ofReal_re]
    apply one_le_pow₀
    apply le_trans _ (re_le_norm _)
    have hi' := ((laplaceIntegrable_I_mul t).mpr hi).integrable
    rw [angFT_eq_integral]
    change 1 ≤ RCLike.re (_ : ℂ)
    rw [← integral_re hi', ← b.integral_normed (μ := volume)]
    refine integral_mono b.integrable_normed hi'.re ?_
    intro x
    simp [f, exp_re]
    by_cases hx : b.normed volume x = 0
    · simp [hx]
    have hx' : |t * x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans ((hs hx).le.trans (min_le_right ..))
    have hc' : 1 ≤ Real.cos (t * x) * 2 := by
      nlinarith [sq_abs (t * x), abs_nonneg (t * x), Real.one_sub_sq_div_two_le_cos (x := t * x)]
    linarith [mul_le_mul_of_nonneg_left hc' (b.nonneg_normed (μ := volume) x)]

end OAI.Analysis.Langlands
