module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsAAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsATree
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsATransfer

/-!
Providers: Brownian API and tree ASIP.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section

namespace Law

theorem provideWiener : WienerAPI := Wiener.api

theorem provideTree : TreeAPI := tree_api

end Law

namespace Assembly.Main

attribute [scoped instance] BlackHoleFormation.Law.provideWiener

end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
