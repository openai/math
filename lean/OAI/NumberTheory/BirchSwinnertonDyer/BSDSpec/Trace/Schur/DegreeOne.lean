module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Places

/-!
# Twisted local factors in degree 1
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian
open BSD BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem degree_one (A : GS K) [A.IsAV]
    (τ : Rho (Galois K)) (ht : τ.Artin)
    (E : IntermediateField ℚ ℂ) (he : ∀ g, τ.char g ∈ E) (v : FPlace K) :
    ∃ Λ, MixedAt E v.q (1/2) Λ ∧
      ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], ℓ ≠ v.p →
        Λ = (frobPoly true ((A.ρVC ℓ).dual.tprod τ.ρ) v).roots := by
  exact degree_one_proof A τ ht E he v

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
