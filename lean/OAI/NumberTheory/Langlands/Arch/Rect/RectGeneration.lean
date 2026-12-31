module

public import OAI.NumberTheory.Langlands.Arch.Rect.Rectangle
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.Principal
public import OAI.NumberTheory.Langlands.Arch.Gauss

/-!
# Gaussian generation of principal Whittaker functions (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands

open _root_.MeasureTheory MGL
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

/-- Full row rank, via a right inverse. -/
def FullRank {K : Type} [CommRing K] {m : ℕ} (X : Mat m K) : Prop :=
  ∃ Y : Matrix (Fin (m+1)) (Fin m) K, X * Y = 1

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] {m : ℕ} (ψ : AddCharacter K)
    (χ : Fin (m+1) → LocalChar K)

/-- Recursion theorem. The two directions are asymmetric: not claiming every
Gaussian D belongs to the model. -/
structure Generates : Prop where
  span :
    KWhittaker ψ (principal χ) ≤ Submodule.span ℂ
      { Y | ∃ W ∈ KWhittaker ψ (principal (χ ∘ Fin.castSucc)),
        ∃ Φ ∈ matGauss m (m+1) K, Y = D ψ Φ W (χ (Fin.last m)) }
  mem :
    ∃ M : ℕ, ∀ W ∈ KWhittaker ψ (principal (χ ∘ Fin.castSucc)),
      ∀ Φ ∈ matGauss m (m+1) K, ∀ p : Mat m K → ℂ,
      IsRealPoly p → (∀ X, p X ≠ 0 → FullRank X) →
      (∃ f : 𝓢(Mat m K, ℂ), ∀ X, Φ X = p X ^ M * f X) →
      D ψ Φ W (χ (Fin.last m)) ∈ KWhittaker ψ (principal χ)

end

class HasGeneration : Prop where
  generates {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K]
    {m : ℕ} {ψ : AddCharacter K} (hψ : ψ ≠ 1) (χ : Fin (m+1) → LocalChar K) :
    Generates ψ χ

export HasGeneration (generates)

end OAI.NumberTheory.Langlands.Arch.Rect
