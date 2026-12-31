module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRelease

-- internal

/-!
# Epoch condition: the interior installation succeeds

`Usually` conditions on this (see `Epoch.Usually`); `Discharge` proves it by
schedule. Behind the API (`Release`), the condition says that

* the anchor (including the sensor) works;
* the released sequence works;
* there's gate control at the anchor for arbitrary gate clusters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch

set_option autoImplicit false

public def Installable [Epoch] : Prop := /-impl-/
  Foundry.Depot Ep.κ Foundry.anchor

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch
