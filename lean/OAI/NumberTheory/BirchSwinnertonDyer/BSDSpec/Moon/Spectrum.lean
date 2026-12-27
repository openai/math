module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Etale

/-!
# Eigenvalues on étale cohomology (finite field)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

open Abelian Trace

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- Geometric Frobenius of a finite field. -/
def GeometricFrob (σ : Galois k) : Prop :=
  ∀ x, σ⁻¹ x = x ^ Nat.card k

/-- Λ is the multiset of Frobenius eigenvalues in degree w, using
**any** permissible ℓ and coefficient embedding. -/
def Spectrum (f : X ⟶ Spec (.of k)) (w : ℕ) (Λ : Multiset ℂ) : Prop :=
  ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], ringChar k ≠ ℓ.val →
    ∀ (V : Rho (Galois k)), Computes f w ℓ V →
      ∀ σ, GeometricFrob σ → V.roots σ = Λ

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
