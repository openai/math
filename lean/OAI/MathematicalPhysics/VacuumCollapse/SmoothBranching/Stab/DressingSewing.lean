module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DeskMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationCasting

/-!
# Sewn output of staffed desks

See Xm, Xo. These desks use the usual assignment of a site from a new run.
Hence their output feeds into the persistence argument for grafted stations,
via `BackAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

public section

class SewingAPI [Costumer] : Prop where
  graft {e : Cal.Env} {d : Desk e.θ} : Staffed e d → d.plant = d.base.graft

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
