module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Characters: arithmetic input

Everything here uses **arithmetic** Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Weak continuity in the indicated coefficient structure. -/
def Weak (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ] (θ : GalAbs K →* ℂ) : Prop :=
  ∀ f : ℂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Continuous (f ∘ θ)

def Thin (θ : GalAbs K →* ℂ) : Prop :=
  ∀ᶠ v : FPlace K in cofinite, v.inertia ≤ θ.ker

/-- Estimates at good places. -/
def Height (θ : GalAbs K →* ℂ) : Prop :=
  ∃ c : ℕ, ∀ᶠ v : FPlace K in cofinite,
    IsIntegral ℤ (θ v.arithFrob) ∧
    (minpoly ℚ (θ v.arithFrob)).natDegree ≤ c ∧
    ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ‖σ (θ v.arithFrob)‖ ≤ (v.q : ℝ)^c

/-- Near the identity there are no collisions under taking Nth powers, among
conjugates of a Frobenius value over some fixed number field. -/
def Collision (θ : GalAbs K →* ℂ) : Prop :=
  ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
    ∀ N : ℕ, 0 < N → ∃ U ∈ 𝓝 (1 : GalAbs K), ∀ᶠ v : FPlace K in cofinite,
      v.arithFrob ∈ U → ∀ σ : ℂ ≃ₐ[E] ℂ,
        σ (θ v.arithFrob)^N = θ v.arithFrob ^ N → σ (θ v.arithFrob) = θ v.arithFrob

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
