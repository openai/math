module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarWork

/-!
# Calendar period feasibility

In addition to the elementary calendar results in CalendarWork, we
use that the period itself is computable. This will just require log 2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section

open Feas Param Cal

class PeriodExec [Device] : Prop where
  period [Session] {p : Precision} {W : Work} : Comp (plan p) W cal.P

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
