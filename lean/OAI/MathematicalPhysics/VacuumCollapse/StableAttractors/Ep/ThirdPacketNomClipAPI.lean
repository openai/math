module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketNomClip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Recording

-- internal

/-!
# The nominal clipping theorem; see `NomClip`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

theorem nomClip : Usually (NomClip gClip flare) := /-impl-/
  Resolver.construction.mono fun k => k.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
