module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.OptimalStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# Link for optimality

We may use the machinery specialized to a request; since the result
does not mention it, we pick an arbitrary request here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal

set_option autoImplicit false

public section

class Sharp : Prop where
  result : Optimality

theorem finish (h : ∀ [Request], Sharp) : Optimality := by
  let : Request := ⟨1, Nat.succ_pos 0⟩
  let : Sharp := h
  exact Sharp.result

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal
