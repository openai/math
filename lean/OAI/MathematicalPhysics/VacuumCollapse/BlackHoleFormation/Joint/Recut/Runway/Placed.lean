module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointPreserveWork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout

/-!
# Realization of wedges in the far tile
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open SmoothBranching.World SmoothBranching.Glue SmoothBranching.Middle

attribute [local instance] fixedLabels fixedTrims makeWorlds

class WedgesOK [Deck] [Mids] [Fars] [Layouts] [Wedges] : Prop where
  realized : Wedges.Realized Deck.ref.G Deck.ref.last
    (fun n => (Layouts.L n).roof.far ⁻¹' (Worlds.w n).mission.U)
    (fun n => (Layouts.L n).roof.far ⁻¹' (Worlds.w n).hidden)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway
