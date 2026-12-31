module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalELog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Pins

/-!
# Pin detuning of the calibrated tickets

Here is where the expansion shots are tied to the calendar
(cf. Xa1.3 for the marker choice; Ib1.1, Ao1.2–Ao1.5 for its use).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

@[expose] public section

open Ultra

class PinRecord [Device] [Running] [Program] [ELog] : Prop where
  ev : Ev (fun [UIdx] => @Merger.Pins ELog.base ELog.core ELog.issue era config ELog.pin)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
