module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.OrbitChart
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ProofCover

/-!
# Realizing unramified finite G-sets by finite étale covers
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

/-- The finite étale cover of an unramified G-set. -/
theorem normal_cover (R : Type) {K S : Type}
    [CommRing R] [Countable R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite S]
    (ρ : Gabs K →* Equiv.Perm S)
    (lc : ∀ i, IsLocallyConstant (fun σ => ρ σ i))
    (h : ∀ σ, Inertial R σ → ∀ i, ρ σ i = i) :
    ∃ (Y : Land) (f : Y ⟶ spec R), Nonempty (OrbitChart ρ f) := by
  exact normal_cover_aux R ρ lc h

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
