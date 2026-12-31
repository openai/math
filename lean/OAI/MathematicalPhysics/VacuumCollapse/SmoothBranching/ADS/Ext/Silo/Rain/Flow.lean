module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Wink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIChamber

/-!
# After the main run

Properties of its limiting metric. Also a characterization of where the
corresponding compact response is vacuum. Used to prepare the private
disks in the exterior (ADS `tprivate`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Stage Ell Room.Station Harbor

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Play] [MainEnv]

def mainHall : Hy (Hall ℝ) := (Play.main 0).hall

variable [Respond] [Backdrop] [Script] [MainLog] [DawnStock]
  [River] [Shed] [Wink]

class Flow : Prop where
  state : Ev (State mainHall dawnVenue River.g)
  stitch : Ev (Stitch mainHall River.g (finalMetric Wink.S) Shed.g)
  source : Ev (∀ x ∈ rawShell 0.36,
    Seed.Chamber.Vacuum (-3 * m ^ 2) (finalMetric Wink.S) x ↔ Wink.S x = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
