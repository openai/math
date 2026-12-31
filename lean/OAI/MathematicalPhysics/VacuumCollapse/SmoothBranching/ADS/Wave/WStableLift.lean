module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStableKeel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Launch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger

/-!
# Sleeving on a regular pump

The fabric and launch data at the regular station over a block.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open Screen Lab Echo

variable [Request] [Design] [Block] [Loom] [OptNorm] [Tidy] [Loft] [Vapor] [Cleared]

def Cleared.fabric : WStable.Fabric :=
  Cleared.x.boat.fabric

namespace WStable

class LaunchLift [SecMetric] [Puffer] [Signal] : Prop where
  runs : Cleared.fabric.Runs
  shots : Cleared.fabric.Shots

end WStable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
