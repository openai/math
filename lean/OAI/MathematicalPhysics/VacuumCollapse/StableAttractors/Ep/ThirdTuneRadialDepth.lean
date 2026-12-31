module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneClearance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

-- internal

/-!
# Tape depth and distance from the station axis

Another way of using the cold-encounter estimate: depth cannot
exceed distance from the station axis (up to subpower factors and
the displacement of the axis). We assume the trivial subpower upper
bound for convenience.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Dominance Tactic.Generic VDom

open Clearance -- internal

@[expose] public def RadialDepth [Epoch] : Prop :=
  ∀ {l : ℋ Kit.Lens} {w x : ℋ (X 4)},
    (uReel tuned).On l w x → K.Bd 0 ((album l).s.d (w 3)) →
    K.g.Dom ((album l).s.d (w 3))
      (H.val ^ (-0.55 : ℝ) + dist x (station.orbit.ray (x 0)))

public theorem radialDepth : Usually RadialDepth := /-impl-/ by
  generic[4] e =>
    have d := demand% Clearance.desk
    have : Ladder := demand% ladder
    intro l w x h depth
    by_cases hx : OffAxis x
    · unfold OffAxis at hx
      vdom! [hx, depth]
    have c := cold d (quiet_axis d hx) h
    have cone : Cone (chartInv x) (H.val ^ (-0.55 : ℝ) + dist x (station.orbit.ray (x 0))) := by
      unfold Cone
      dominance only [axis_inv d x]
    dominance +defeq only [c.squeeze d cone, depth, Clearance.pos l w]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
