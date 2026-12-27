module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.BuildStage
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.SiteMap.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.SiteMap.Realization

/-!
# Accessor for implementation proofs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open CategoryTheory MonoidalCategory H2 _root_.Filter Filter Topology

variable {I R J K : Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
theorem stage_eq [CharZero K] (s : SiteMap I R J K) (m : Menu I) :
    s.stage m = buildStage s m := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
