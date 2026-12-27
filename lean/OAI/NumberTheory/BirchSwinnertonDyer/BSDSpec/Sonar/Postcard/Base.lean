module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Statements
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Hermite
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.AVImpl.AVTools

/-!
# Tools for Postcard: family fields, prime estimates, reduction of H¹
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

theorem town (K : Type) [Field K] [NumberField K] [Places K] : TownBase K := by
  exact ⟨
    ⟨hermite, fun _ _ _ ↦ family_primitive, least_cover,
      fun _ _ _ ha hs h3 hc ↦ AVImpl.fixes3 ha hs h3 hc⟩,
    AVImpl.tools K,
    estimates K⟩

theorem cover_exists {K : Type} [Field K] [NumberField K] [Places K]
    (S : Finset (FPlace K)) (d : ℕ) : ∃ L, Cover (standard K) S d L :=
  let ⟨L, h⟩ := (town K).exists_cover S d
  ⟨L, h.1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
