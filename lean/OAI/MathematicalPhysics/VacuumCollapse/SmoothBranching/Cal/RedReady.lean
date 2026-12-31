module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalELog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.StationAPI

/-!
# Red station ready on the calibration seam

This carries the contracting-chamber preparedness tests for the emitter
and Jacobi maximum arguments, on calibration data (before launching).
See `Emitter.Ready`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

open Ultra

class RedReady [Device] [Running] [Program] [ELog] : Prop where
  ready : Ev (∃ s : EmitterStart, @Emitter.Ready s ELog.base config era ELog.issue)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
