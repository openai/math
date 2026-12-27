module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

set_option autoImplicit false

open scoped BSDSpec.Abelian

/-- ℓ-adic continuity, using the weak topology from all algebraic linear
functionals over ℚ_ℓ. For compact source, equivalently the function takes
values in a finite-dimensional ℚ_ℓ-subspace and is continuous there:
if not contained in any such subspace, a linear functional can be
unbounded on the image; on finite-dimensional subspaces this is just
coordinate continuity. No ℂ topology used. -/
def Weak (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] {X : Type*} [TopologicalSpace X]
    (c : X → ℂ) : Prop :=
  ∀ f : ℂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Continuous (fun x => f (c x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
