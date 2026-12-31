module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseFrequencies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# A nonstandard cylinder

The instance `[HPeriod]` bundles a family of periods. At each ultrafilter
index (`[UIdx]`), we have a cylinder (`[Period]`). External definitions
may take this family parameter directly.

This bundle avoids using the function instance `[[UIdx] → Period]`
directly, which could not reliably synthesize itself by typeclass inference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

open Ultra

/-- A family of time periods, for nonstandard analysis. -/
class HPeriod where
  period [UIdx] : Period

attribute [instance_reducible] HPeriod.period
attribute [instance low] HPeriod.period

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
