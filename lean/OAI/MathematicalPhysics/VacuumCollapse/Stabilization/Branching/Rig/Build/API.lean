module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePrep
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.SingleSpec
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build

/-!
# Finishing placements

Given individual pulses for a sweep of prepared data, obtain exact
stations and the desired optical outputs, through standard orders.
-/

set_option autoImplicit false
public section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench

class Supply : Prop where
  finish [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief] {a : Hy Lot}
      {s : Hy Pulse.Songs} : Sweep a → Pulse.Singly a s → Finish a

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build
