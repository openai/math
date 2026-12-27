module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.MakeMark

/-!
# Point arrow calculus

Implemented in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.MakeMark`; see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessMark` for the accessor.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

noncomputable def atlas (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) :
    Atlas e hs := by
  exact (Make.atlasSeal e hs).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
