module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Recover

/-!
# Recovering root data from averaged Weyl densities
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S : Finset V}
variable {Γ : Subgroup (V ≃ₗᵢ[ℝ] V)} {X : AddSubgroup V}

variable [FiniteDimensional ℝ V] [Fintype Γ]

/-- Equality of the averaged densities up to a positive constant recovers the two
reduced root systems together with the integral lattice up to an isometry.
Moreover on the orthogonal complement this isometry acts as some element of Γ.
Two criteria for recovering up to Γ are:
* no movement by Γ of the non-reduced components of Ψ (e.g., none repeated-isometric);
* or a common Γ-stable root lattice. -/
theorem recover (hx : ∀ g ∈ Γ, ∀ x ∈ X, g x ∈ X)
    (hr : Input Γ X R) (hs : Input Γ X S)
    (he : span R = span S) (hst : ∀ g ∈ Γ, ∀ x ∈ span R, g x ∈ span R)
    {c : ℝ} (hc : 0 < c)
    (law : ∀ x, (∑ g : Γ, density R (g.val x)) = c * ∑ g : Γ, density S (g.val x)) :
    ∃ f : V ≃ₗᵢ[ℝ] V,
      (∀ α, f α ∈ S ↔ α ∈ R) ∧ (∀ x, f x ∈ X ↔ x ∈ X) ∧
      (∃ g ∈ Γ, ∀ x ∈ (span R)ᗮ, f x = g x) ∧
      (FixedBC Γ (envelope Γ R S) → f ∈ Γ) ∧
      (lattice R = lattice S → (∀ g ∈ Γ, ∀ x ∈ lattice R, g x ∈ lattice R) → f ∈ Γ) := by
  exact match_envelope hx hr hs he hst hc law

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
