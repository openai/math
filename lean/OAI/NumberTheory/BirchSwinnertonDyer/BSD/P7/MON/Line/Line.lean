module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Recognition

/-!
# Line companions
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Change the coefficient structure, keeping all unramified data
away from the two residue characteristics. -/
theorem companion (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ] {θ : GalAbs K →* ℂ}
    (hw : Weak ℓ θ) (ht : Thin θ) (hh : Height θ) (hc : Collision θ)
    (ℓ' : Primes) [Algebra ℚ_[ℓ'] ℂ] :
    ∃ (θ' : GalAbs K →* ℂ) (E : IntermediateField ℚ ℂ),
      Weak ℓ' θ' ∧ Thin θ' ∧ FiniteDimensional ℚ E ∧
        ∀ v : FPlace K, v.p ≠ ℓ → v.p ≠ ℓ' →
          (v.inertia ≤ θ.ker ↔ v.inertia ≤ θ'.ker) ∧
          (v.inertia ≤ θ.ker →
            θ v.arithFrob = θ' v.arithFrob ∧ θ v.arithFrob ∈ E) := by
  exact companionImpl ℓ hw ht hh hc ℓ'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
