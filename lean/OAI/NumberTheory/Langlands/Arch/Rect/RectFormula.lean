module

public import OAI.NumberTheory.Langlands.Arch.Rect.RectBounds
public import OAI.NumberTheory.Langlands.Tests
public import OAI.NumberTheory.Langlands.RS.Integral

/-!
# Fourier formulas for rectangular kernel (interface)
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

/-- Kernel duality and the last-column integration formula. -/
structure Formulas : Prop where
  tilde_D {b : ℝ} {W} (hW : Input m ψ b W) (Φ) (χ) :
    RS.tilde (D ψ Φ W χ) =
      (χ (-1) : ℂ) ^ m • D ψ⁻¹ (matFT ψ⁻¹ Φ) (RS.tilde W) χ⁻¹
  integrable_square (P : 𝓢(Matrix (Fin m) (Fin m) K, ℂ)) (h g : MGL m K) :
    Integrable (fun u : unip m K => P ((h⁻¹).val * u.1.val * g.val) * ψ⁻¹.whit u) (du _)
  A_embed (hstd : ψ = stdCharacter K ∨ ψ = (stdCharacter K)⁻¹)
    (Φ : 𝓢(Mat m K, ℂ)) (P : 𝓢(Matrix (Fin m) (Fin m) K, ℂ)) (f : 𝓢(Fin m → K, ℂ))
    (hΦ : ∀ X, Φ X = P (X.submatrix id Fin.castSucc) * f (X.col (Fin.last m)))
    (h g : MGL m K) :
    A ψ Φ h (embedUL (Nat.le_succ m) g) =
      detNorm h * vecFT ψ⁻¹ f (lastRow h) *
        ∫ u : unip m K, P ((h⁻¹).val * u.1.val * g.val) * ψ⁻¹.whit u ∂(du _)

end

class HasFormulas : Prop where
  formulas {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K]
    (m : ℕ) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    Formulas m ψ

export HasFormulas (formulas)

end OAI.NumberTheory.Langlands.Arch.Rect
