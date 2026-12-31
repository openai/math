module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.RecutAPI
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointPreserveWork

/-!
# Runway interface

For a preassigned area budget `L`, choose a test pre-run; the hot
region will be strictly black, and the enclosure budget achievable by
a compact recutting anchored there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open Filter SmoothBranching.World

class TestPlan where
  test : ℝ → Test

class Win [Worlds] [TestPlan] : Prop where
  ok (L : ℝ) : ∀ᶠ n in atTop,
    let w := Worlds.w n
    (TestPlan.test L).hot w.mission ⊆ w.hidden ∧ Prospects w.mission (TestPlan.test L) L

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway
