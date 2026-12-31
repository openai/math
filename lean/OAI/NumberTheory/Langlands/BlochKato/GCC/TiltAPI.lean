module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Complex.Circle

/-!
Projective lift and locally permutation character lattice inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

/-- Irreducible projective representations lift. -/
def ProjectiveLift (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (α : H →* (Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ V)),
    (∀ f v, Continuous fun h ↦ α h f v) →
    (∀ f, (∀ h, α h f = f) → ∃ c : ℂ, f = c • 1) →
    ∃ ρ : H →* (V ≃ₗ[ℂ] V), (∀ v, Continuous fun h ↦ ρ h v) ∧
      ∀ h, (ρ h).conjAlgEquiv ℂ = α h

/-- Characters form directed union of permutation modules. -/
def FilteredLine {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∀ s : Set (H →ₜ* Circle), s.Finite →
    ∃ (I : Type) (_ : Fintype I) (b : I → H →ₜ* Circle),
      (∀ χ ∈ s, ∃ n : I → ℤ, χ = ∏ i, (b i) ^ n i) ∧
      (∀ n : I → ℤ, ∏ i, (b i) ^ n i = 1 → n = 0) ∧
      ∀ g : G, ∃ σ : I ≃ I, ∀ (i : I) (h k : H), (k : G) = g * h * g⁻¹ → b (σ i) k = b i h

structure Tilt {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop where
  lift : ProjectiveLift H
  line : FilteredLine H

end OAI.NumberTheory.Langlands.BlochKato.GCC
