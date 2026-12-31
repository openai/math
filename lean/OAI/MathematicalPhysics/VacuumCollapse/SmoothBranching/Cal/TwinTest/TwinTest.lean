module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Twin-channel test

Forces paths, even in finite reachability problems, through separated
channels. The parameter controls which channel is available. A strict
condition to allow for weak perturbations.

See `Cal.Access` for our use of the test (there as part of an auxiliary
access commitment). See `Cal.TwinTransfer` for stability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section

open Geometry World

def TwinTest (g : V 4 → Mat 4 4) (d : unitInterval) (D : ℝ) : Prop :=
  ∀ x y z : V 4, x 0 = -D → y 0 = 0 → z 0 = D →
    (Lor.ofSlice g).Causal (shell rim stop) x y →
    (Lor.ofSlice g).Causal (shell rim stop) y z →
    (0.01 < sp y 2 ∧ d ≠ 1) ∨ (sp y 2 < -0.01 ∧ d ≠ 0)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
