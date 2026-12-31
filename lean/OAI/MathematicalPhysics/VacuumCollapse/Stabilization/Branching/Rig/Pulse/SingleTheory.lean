module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.SingleSpec
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePrep
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

/-!
# Individual pulses: existence contract

The construction through all standard orders, for ordinary finite depth.
See `SingleSpec` for the output, `RigM.Core.Prep` for the prepared charts and
the input conditions on the family.

The contract covers both weak and strong placements. Even here (the
single-pulse level) there is coordination across arbitrarily many slots,
notably using a common family of strong inner models, as needed for
comparisons of their optical phases.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse
open SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.Rig.Depth Bench

class SingleTheory : Prop where
  single [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] (hK : Std 0 K)
    {a : Hy Lot} (ha : Sweep a) : ∃ s, Singly a s

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
