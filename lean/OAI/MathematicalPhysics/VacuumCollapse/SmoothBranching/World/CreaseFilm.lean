module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CreaseMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreasePaint

/-!
# Success in the C construction, retaining geometric detail
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

public section

open Filter Set

/-- Makes explicit the particular workspace trimming used to get `WinC`,
along with several intermediate facts. -/
structure Film (w : Workspace) (d : Data) (gi ge : V 4 → Mat 4 4) (F : Sky w.N)
    (p : Emitter.Profile) : Prop where
  complete : w.CompletesC d gi F p w.preC w.HC
  historical : Crease.Historical w.g (w.preC ∩ w.P) w.P w.HC w.h w.preC w.D F
  wall : Crease.Geometry w
  box : BoxMatch w.g w.ec w.ann ge
  hot : Crease.Hot w
  param : Crease.Param w.g w.P w.HC
  paint : F.Paint w.g w.h (w.preC ∩ w.P) w.preC w.P w.D
  sky : F.End w.g w.h (w.preC ∩ w.P) w.preC w.P w.D

class PrincipalRun [Run] [Chambers] [Worlds] [Skies] [EmitterStart] : Prop where
  film : ∀ᶠ n in atTop,
    Film (Worlds.w n) (Run.d n) (Chambers.gi n) (Chambers.ge n)
      (Skies.sky n) EmitterStart.profile

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
