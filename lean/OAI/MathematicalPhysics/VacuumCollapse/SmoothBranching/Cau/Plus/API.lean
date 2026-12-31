module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.FinishAPI

/-!
# Additional causal results: run interface
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus

set_option autoImplicit false
@[expose] public section

open Set Filter
open scoped ContDiff Topology

open World

/-- Alongside `WinA`. -/
class PlusA [Run] [Chambers] [Closed.Passage] [Worlds] [Skies] [Strips] [EmitterStart] :
    Prop where
  success : ∀ᶠ n in atTop,
    let w := Worlds.w n
    let F := Skies.sky n
    let B := w.preA (Closed.Passage.h n) (Strips.s n)
    let M := B ∩ w.P
    w.WinsA Run.r (Run.d n) (Chambers.gi n) (Chambers.ge n)
      (Closed.Passage.repaired n) (Closed.Passage.h n) F (Strips.s n) EmitterStart.profile →
    ∀ a γ, (∀ i, w.Chip EmitterStart.profile M true i (a i) (γ i)) →
      w.g.PastComplete M → w.g.Ends M w.P w.D →
      FurtherA w.g M w.σ w.P w.h B F a γ

/-- Alongside `WinC`. -/
class PlusC [Run] [Chambers] [Worlds] [Skies] : Prop where
  success : ∀ᶠ n in atTop,
    let w := Worlds.w n
    let F := Skies.sky n
    w.Ready ∞ (Run.d n) (Chambers.gi n) F →
    ∀ B, let M := B ∩ w.P
      w.Pre B → w.g.MG M w.σ → CausalConclusionC w.g M w.σ w.P w.h B w.D F →
      w.g.PastComplete M → w.g.Ends M w.P w.D →
      Further w.g M w.σ w.P w.h B F

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus
