module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchRun
public import Mathlib.Tactic.ScopedNS

/-!
# Common pre-launch target order

This is just the part of `Run` describing the target order of regularity. All
assumptions taken before launching (notably station assumptions) will be expressed
using `Target` rather than `Run`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

class Target where
  r : ℕ
  hr : 100 ≤ r

abbrev Run.target [Run] : Target := ⟨Run.r, Run.hr⟩

abbrev Target.run [Target] (d : ℕ → Data) : Run := ⟨Target.r, Target.hr, d, fun _ => 0⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Target] attribute [instance] SmoothBranching.Run.target

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
