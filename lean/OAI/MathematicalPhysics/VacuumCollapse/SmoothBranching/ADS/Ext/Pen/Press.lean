module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCore

/-!
# Interaction ranks for the pen families — contract

These are the physical/optical dictionaries of ADS, bchirp.
At this stage we test the ranks on the planar geometry (just the
first velocity component, no shim), in the standard flat frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Press

set_option autoImplicit false

@[expose] public section

def left : Finset (Fin 24) :=
  Finset.univ.filter (·.val < 12)

/-- Contract (for the specific press chosen). -/
class Rank [Press] : Prop where
  physical : Gen.Physical (family false).u (family false).wt
  optical : Gen.Optical left (family true).u (family true).wt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Press
