module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGeometry

/-!
# Size of action perturbations

We track the perturbation of linear operators with a common
bound `kitSize`, roughly `√M` times a factor under every inverse power of `M`.
This file also gives the corresponding bound on the background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open scoped FastInstances FastInstances.Normed

def kitSize [Request] [Design] [Moment] : ℝ :=
  M ^ (0.5 : ℝ) * d ^ (-(S 599 : ℝ))

class StageSmall [Request] [Design] [Scene] [Stage] : Prop where
  small (w : List (Fin 4)) :
    Ev (∀ p, ‖Ederivs w pump p‖ ≤ kitSize)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
