module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Decay
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Laplace inversion on the imaginary axis

Translates the Fourier inversion and Riemann–Lebesgue results to our normalization.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open MeasureTheory Filter
open scoped FourierTransform Real

private lemma scaled (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = laplace f (Complex.I * ↑(-(2 * π) * w)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, laplace]
  simp only [smul_eq_mul]
  congr 1
  ext1 x
  push_cast
  ring_nf

lemma laplace_inversion {f : ℝ → ℂ} {x : ℝ}
    (hf : Integrable f)
    (hL : Integrable (fun y : ℝ ↦ laplace f (Complex.I * y)))
    (hx : ContinuousAt f x) :
    (∫ y : ℝ, Complex.exp (-Complex.I * y * x) * laplace f (Complex.I * y)) /
      (2 * π) = f x := by
  have hπ : 0 < 2 * π := by positivity
  have hF : Integrable (𝓕 f) := by
    rw [show 𝓕 f = _ from funext (scaled f)]
    exact hL.comp_mul_left' (neg_ne_zero.mpr hπ.ne')
  let g := fun y : ℝ ↦ Complex.exp (-Complex.I * y * x) * laplace f (Complex.I * y)
  have hs := Measure.integral_comp_mul_left g (-(2 * π))
  rw [abs_inv, abs_neg, abs_of_pos hπ, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat, inv_mul_eq_div] at hs
  rw [← hs, ← hf.fourierInv_fourier_eq hF hx, Real.fourierInv_eq_fourier_neg, scaled, laplace]
  simp only [scaled, g]
  congr 1
  ext1 y
  congr 2
  push_cast
  ring

lemma tendsto_laplace_cocompact (f : ℝ → ℂ) :
    Tendsto (fun y : ℝ ↦ laplace f (Complex.I * y)) (cocompact ℝ) (nhds 0) := by
  have hπ : -(2 * π) ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [← (Homeomorph.mulLeft₀ _ hπ).map_cocompact, tendsto_map'_iff]
  rw [show (fun y : ℝ ↦ laplace f (Complex.I * y)) ∘ (Homeomorph.mulLeft₀ _ hπ) =
    𝓕 f from (funext (scaled f)).symm]
  exact Real.zero_at_infty_fourier f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
