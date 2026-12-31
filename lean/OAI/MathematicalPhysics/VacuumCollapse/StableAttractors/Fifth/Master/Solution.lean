module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Contract
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Build -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Evolution -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPricing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitFiring -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScatter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterSplitWorks -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGateProof

-- internal

/-!
# Solution of a tuned master bank

Apply `Master.Evolution` to the reliable machine of `Master.Build`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

/-- Master pump theorem (with `Master.build`). Supply certifies the
oscillator and provides an HF output matching the desired profile.
See `Master.Contract`. -/
theorem solution : Usually (
    ∀ (r : ℋ Addr) (s : ℋ Socket) (t : ℋ (X 3 → ℂ)), Valid s t →
    Installed (layout r s t) → Provides (layout r s t) s t (supply r s t)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Physics := {
      toDesigned := demand% Ep.designed
      toPricing := demand% pricing
      toScatterLaw := demand% scatterLaw
      toGateTwist := demand% Ep.gateTwist
      toSplitGood := demand% Ep.splitGood
      toFiring := demand% firing
    }
    apply solutions_of_exists
    refine ⟨fun r s t => answer (selected r s t) s, ?_⟩
    intro r s t hv hi
    exact Setup.solution ⟨builds r s t hv, hv, hi⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
