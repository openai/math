module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords

/-!
# Protected-region radial fronts

This file defines the radial fronts on individual time slices for the repair
argument (manuscript Al1). Keeping this little vocabulary separate helps
minimize the imports for the repair interface.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair

set_option autoImplicit false
noncomputable section

/-- Outward depth from a closed front. -/
def depth (b : V 3 → ℝ) (x : V 3) : ℝ :=
  rad x - b (angle x)

def zone (b : V 3 → ℝ) (d : ℝ) : Set (V 3) :=
  {x | depth b x < d}

/-- The front has controlled Lipschitz constant and clearance of both edges. -/
structure Front (lo : ℝ) (L : NNReal) (b : V 3 → ℝ) : Prop where
  rim_lt : World.rim < lo
  lower {x} (hx : rad x = 1) : lo ≤ b x
  upper {x} (hx : rad x = 1) : b x ≤ World.stop
  lip : LipschitzOnWith L b {x | rad x = 1}

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair
