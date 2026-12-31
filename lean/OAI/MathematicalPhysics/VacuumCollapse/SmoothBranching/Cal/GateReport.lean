module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalELog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Gate

/-!
# Calibration: expansion gate passage

In both geometries (characteristic full sheet and crease) the
calibrated station supplies the gate geometry and damping in E.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

public section

open Ultra Merger

class GateOK [Target] [ELog] : Prop where
  ev : Ev (fun [UIdx] => @GateReady _ ELog.base ELog.gauge ELog.core)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
