module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere

/-!
# Shared cuts and triad

Reflecting proof: the exact exterior in ADS Chapter G. The outer
nominal geometry, geometry on a chord, and all template choices
share these two data. The cut is matched using observations made
before the final rounding. Directions are in lab coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Triad and cut of the pump. -/
class Lens [Request] [Design] [Block] where
  /-- Maps pilot directions to lab directions, at rounded station. -/
  tri : KMat 3 3
  /-- Time of the wall cut. -/
  cut : KS2 → K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
