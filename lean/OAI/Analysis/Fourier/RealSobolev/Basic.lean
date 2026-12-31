module

public import OAI.Analysis.Fourier.RealSobolev.Definition

/-!
# The Fourier distance separates physical fields

The weight never vanishes, so equality of weighted coefficients
determines the complex L² transform. Plancherel then determines the
complexified spatial field, hence every real component.
-/

namespace OAI.Analysis.Fourier.RealSobolev

public section

open MeasureTheory
open scoped FourierTransform Real

variable {d m k : ℕ}

theorem weighted_sub (d m k : ℕ) (f g : Field d m) :
    weighted d m k (f - g) =ᵐ[volume] weighted d m k f - weighted d m k g := by
  unfold weighted
  let U := EuclideanSpace ℝ (Fin d)
  let V := EuclideanSpace ℂ (Fin m)
  have subtract (a b : Lp V 2 (volume : Measure U)) : 𝓕 (a - b) = 𝓕 a - 𝓕 b :=
    (Lp.fourierTransformₗᵢ U V).map_sub a b
  rw [map_sub, subtract]
  filter_upwards [Lp.coeFn_sub
    (𝓕 ((complexify m).compLpL 2 volume f)) (𝓕 ((complexify m).compLpL 2 volume g))] with ξ hξ
  simp only [Pi.sub_apply, hξ, smul_sub]

theorem complexify_injective (m : ℕ) : Function.Injective (complexify m) := by
  intro v w e
  ext i
  have h : (v i : ℂ) = w i := congrArg (fun z : EuclideanSpace ℂ (Fin m) => z i) e
  exact Complex.ofReal_injective h

theorem coefficients_injective :
    Function.Injective (coefficients d m (k := k)) := by
  intro f g e
  let J := (complexify m).compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hF : 𝓕 (J f.1) = 𝓕 (J g.1) := by
    apply Lp.ext
    filter_upwards [f.2.coeFn_toLp, g.2.coeFn_toLp] with ξ hf hg
    have hw : 0 < Real.sqrt (1 + (2 * π * ‖ξ‖) ^ 2) ^ k := by positivity
    have he : weighted d m k f.1 ξ = weighted d m k g.1 ξ := by
      rw [← hf, ← hg]
      exact congrArg (fun w => w ξ) e
    exact smul_right_injective _ hw.ne' he
  have he : J f.1 = J g.1 := (Lp.fourierTransformₗᵢ _ _).injective hF
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(complexify m).coeFn_compLpL f.1, (complexify m).coeFn_compLpL g.1] with x hf hg
  exact complexify_injective m (hf.symm.trans ((congrArg (fun w => w x) he).trans hg))

theorem dist_eq_coefficient_dist (f g : Space d m k) :
    dist f g = dist (coefficients d m f) (coefficients d m g) := rfl

theorem dist_eq_zero (f g : Space d m k) : dist f g = 0 ↔ f = g := by
  rw [dist_eq_coefficient_dist, _root_.dist_eq_zero]
  exact coefficients_injective.eq_iff

end

end OAI.Analysis.Fourier.RealSobolev
