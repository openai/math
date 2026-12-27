module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.SiteMap.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.MellinDef

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.StageAccess

/-!
# The exact Mellin identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

variable {I R J K : Type} [Nonempty I] [CommRing R] [CharZero R]
  [NormedField K] [CharZero K]

theorem SiteMap.exact_stage (s : SiteMap I R J K) (m : Menu I) :
    (s.stage m).Exact := by
  rw [stage_eq]; exact exact_buildStage ..

attribute [instance] SiteMap.exact_stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
