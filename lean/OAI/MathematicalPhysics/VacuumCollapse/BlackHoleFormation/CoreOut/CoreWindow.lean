module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Plus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Actual

/-!
# A local high-order vacuum window

An extra guarantee of an AF row. Only pointwise existence per reply;
no uniformity or stability in high norms required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open Filter SmoothBranching.ADS.Star SmoothBranching.World
open scoped Topology Matrix.Norms.Elementwise

/-- Somewhere on the chamber horizon, there is a local vacuum passage
at a high order (unrelated to the extension chosen to compute the
fold). -/
def Windowable (c : Core) (j : ℕ) : Prop :=
  ∃ (g : V 4 → Mat 4 4) (x : V 4), eCoords ∈ 𝓝 x ∧ c.h.gap x = 0 ∧
    ContDiffAt ℝ (j + 5 : ℕ) g x ∧
    ∀ᶠ y in 𝓝 x, Sliced (g y) ∧ Coord.ricci g y = c.lam • g y ∧
      (c.h.gap y ≤ 0 → g y = c.ge y)

class Windows [Core.Plus] [ECore] [Run] [Chambers] [EmitterStart] [Closed.Passage] [Folds] :
    Prop where
  often : ∀ᶠ n in atTop, Windowable (actual n) Core.Plus.j

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut
