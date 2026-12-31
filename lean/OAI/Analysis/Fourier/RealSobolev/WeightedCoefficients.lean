module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Real coordinates for weighted Fourier coefficients

Mix the coefficients at opposite frequencies by the unitary Hartley
change of coordinates. For a real field the result is real. These
coordinates allow curl and the Leray projection to act on real L².

Frequencies are in cycles per unit length. Thus the radian frequency
in the Gevrey weight is 2π‖ξ‖.
-/

namespace OAI.Analysis.Fourier.RealSobolev

public section

open _root_.MeasureTheory
open scoped Real FourierTransform

/-- The physical representative f has weighted coefficients q. With ρ = 0
this uses just the inhomogeneous Sobolev weight of order k. -/
inductive HasWeightedCoefficients {d m : ℕ} (k : ℕ) (ρ σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (q : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume (α := EuclideanSpace ℝ (Fin d)))) : Prop
  | of_fourier (z : Lp (EuclideanSpace ℂ (Fin m)) 2
      (volume (α := EuclideanSpace ℝ (Fin d))))
      (physical : z =ᵐ[volume] fun x => WithLp.toLp 2 (fun j => (f x j : ℂ)))
      (spectral :
        let F := 𝓕 z
        ∀ᵐ ξ ∂volume,
          let r := 2 * π * ‖ξ‖
          let w := Real.sqrt (1 + r ^ 2) ^ k * Real.exp (ρ * r ^ σ)
          WithLp.toLp 2 (fun j => (q ξ j : ℂ)) =
            w • (((1 + Complex.I) / 2) • F ξ + ((1 - Complex.I) / 2) • F (-ξ)))

theorem HasWeightedCoefficients.unique {d m k : ℕ} {ρ σ : ℝ}
    {p q : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume (α := EuclideanSpace ℝ (Fin d)))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (a : HasWeightedCoefficients k ρ σ g p) (b : HasWeightedCoefficients k ρ σ g q) :
    p = q := by
  obtain ⟨f, hf, e⟩ := a
  obtain ⟨f', hf', e'⟩ := b
  have : f' = f := Lp.ext (hf'.trans hf.symm)
  subst f'
  apply Lp.ext
  filter_upwards [e, e'] with ξ h h'
  ext i
  exact Complex.ofReal_injective <| congrArg (fun v : EuclideanSpace ℂ (Fin m) => v i)
    (h.trans h'.symm)

end

end OAI.Analysis.Fourier.RealSobolev
