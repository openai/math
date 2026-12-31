module

public import OAI.NumberTheory.Langlands.Arch.Rect.Rectangle
public import OAI.NumberTheory.Langlands.Arch.Decay

/-!
# Convergence and estimates for rectangular kernel (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open _root_.MeasureTheory MGL
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] (m : ℕ) (ψ : AddCharacter K)

/-- Hypotheses on the input. -/
structure Input (b : ℝ) (W : MGL m K → ℂ) : Prop where
  continuous : Continuous W
  whit : ψ.IsWhittaker W
  decay : Decay b W

/-- Well-definedness and bounds. -/
structure Estimates : Prop where
  integrable_aFn (Φ : 𝓢(Mat m K, ℂ)) (h g) :
    Integrable (aFn ψ Φ h g) (du _)
  continuous_A (Φ : 𝓢(Mat m K, ℂ)) :
    Continuous (Function.uncurry (A ψ Φ))
  integrable_dFn {b : ℝ} {W} (hW : Input m ψ b W) (Φ) (χ) (g) :
    Integrable (dFn ψ Φ W χ g) (unipLocalQ m K)
  decay_dAbs (b : ℝ) (χ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ W, Input m ψ b W → ∀ Φ, Decay c (dAbs ψ Φ W χ)

end

class HasEstimates : Prop where
  estimates {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K]
    (m : ℕ) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    Estimates m ψ

export HasEstimates (estimates)

end OAI.NumberTheory.Langlands.Arch.Rect
