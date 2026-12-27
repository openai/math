module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Stage

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.BuildStage

/-!
# The row realization
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open CategoryTheory MonoidalCategory H2 _root_.Filter Filter Topology

variable {I R J K : Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
noncomputable def SiteMap.stage [CharZero K] (s : SiteMap I R J K) (m : Menu I) : Stage s m := by
  exact buildStage s m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
