module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun

/-!
# The common calibrated anchor

In place of a deep asymptotic pin and a book of issues, use an anchor station
with strict horizon dynamics. From the calibration stages through final
assembly we use this station to match up assumptions for the various inputs
to the launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false

public section
open SmoothBranching

open SmoothBranching.Ultra

class Anchor where
  base : Hy BaseStation
  gauge : Hy BiGauge

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
