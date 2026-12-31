module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMCharge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.HandoffTarget
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Tame

/-!
# First-order control of secants of input chests
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section

open Set Filter AP SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Tame quadruple of chests with pointwise secant convergence both
in the late slab and along the radiation tail. -/
structure Ready (θ : Quad) (n : ℕ) (A : ℝ) (c : Hy (Four → Chest)) : Prop where
  tame : θ.Tame (Chest.Near n (7 * A)) c
  calm : θ.Calm (Chest.late (7 * A)).set (fun i => (c i).u)
  resumed : θ.Calm (Ici (5 * A) ×ˢ {0}ᶜ) (fun i => Spatial.resumed A (c i))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
