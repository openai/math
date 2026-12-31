module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Policy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Syntax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus

/-!
# Real calls at archive points

Here is how we access parameters for real calls to check at a new
year that

* the through-wall station is correct,
* the mask for the new nomination provides good clearance,
* renewal on the exterior margins is correct.

These calls only matter at years later than year zero. Compare ADS
`rattach`, renewal: we *carry* real tests so we can invoke the old work
at a different year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section

open Stage

class Brief [Request] [Design] [Forecast] where
  /-- For the upper surveys. -/
  hiLedger (p : Input) (t s : Bus) : Relay.Ledger ℝ
  /-- For the lower surveys. -/
  loLedger (p : Input) (t s : Bus) : Relay.Ledger ℝ
  /-- Parameters and poses, for a real call to the effective calculator. -/
  reel (p : Input) (t s : Bus) (k : Case) : Marshal.Reel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
