module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCorePrep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.SingleSpec

/-!
# Finishing placements

Given individual pulses for a sweep of prepared data, obtain exact
stations and the desired optical outputs, through standard orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build

set_option autoImplicit false
public section

open Ultra Zoom Bench

class Supply : Prop where
  finish [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief] {a : Hy Lot}
      {s : Hy Pulse.Songs} : Sweep a → Pulse.Singly a s → Finish a

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build
