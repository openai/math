module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.FinishAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.HistoryStatement

/-!
# The creased horizon output to headline assembly

Like `WinA` (`World.FinishAPI`), `WinC` concerns one sequence of launched data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

public section

open Filter

/-- For all sufficiently late launches, success at the creased horizon
causal conclusions. -/
class WinC [Run] [Chambers] [Worlds] [Skies] [EmitterStart] : Prop where
  success : ∀ᶠ n in atTop,
    let w := Worlds.w n
    let F := Skies.sky n
    ∃ B H,
      w.CompletesC (Run.d n) (Chambers.gi n) F EmitterStart.profile B H ∧
      Crease.Historical w.g (B ∩ w.P) w.P H w.h B w.D F

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
