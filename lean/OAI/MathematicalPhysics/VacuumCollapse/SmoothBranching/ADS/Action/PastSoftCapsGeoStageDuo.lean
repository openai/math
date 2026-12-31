module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStageCost

/-!
# Doubled solder costs

Companion to `StageCost` with bounds on the doubled field itself
(as opposed to one-sided completions), plus smoothness of both completions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open scoped ContDiff Matrix.Norms.Elementwise

class StageDuo [Request] [Design] [Scene] [Stage] : Prop where
  cm : Ev (Cm ESU 2 (bothSolder pump))
  bound : Ev (∀ w : List (Fin 4), w.length ≤ 2 → ∀ p : ESU,
    ‖Ederivs w (fun q => bothSolder pump q - 1) p‖ ≤ kitSize)
  lip : Ev (∀ w : List (Fin 4), w.length ≤ 1 → ∀ p q : ESU,
    dist (Ederivs w (bothSolder pump) p) (Ederivs w (bothSolder pump) q) ≤ kitSize * dist p q)
  split_cm (b) : Ev (Cm ESU ∞ (splitSolder b))
  metric_cm (b) : Ev (Cm ESU ∞ (splitMetric b))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
