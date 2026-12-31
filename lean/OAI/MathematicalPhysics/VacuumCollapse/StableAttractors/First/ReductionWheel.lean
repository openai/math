module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleWheel

/-!
# Reduction used for correcting the wheel
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

/-- The anchor for D. -/
def anchor [Cut] [Trial] (u : X 4) : Red.Anchor where
  e := well
  d := (well + Red.lip) / 2
  g := (wheel u).g

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
