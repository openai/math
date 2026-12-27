module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Lifter.Finish

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 Filter

universe u

theorem lifting : ∀ᶠ k in huge, ∀ᶠ s in k.life, Lifting.{u} s := by
  exact Eventually.of_forall Lifter.finish

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
