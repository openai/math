module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Daybreak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Make.Aura

/-!
# The epoch phase operation

Implemented in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Make.Aura`; see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessAura` for the accessor.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

noncomputable def phase (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) :
    e.Phase hs := by
  exact (Make.phaseSeal e hs).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
