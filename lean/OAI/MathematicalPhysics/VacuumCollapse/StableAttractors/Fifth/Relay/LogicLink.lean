module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicHopAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitFiring
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPricing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Solution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScatter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterSplitWorks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGateProof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitPageCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

/-!
# Logic: linking the interfaces after tuning

Bring together the ingredients for the estimates through Logic:
price bounds, master drives, twist, scattering.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

open scoped Tactic.Generic

private theorem budget : Usually (8 ^ maxCount * gainBudget ≤ lineBudget) := by
  let b := 21200000
  have h₁ : Early b maxCount :=
    (Early.num (by decide : 17000000 < b)).map (· ^ 5)
  have h₂ : Early b gainBudget :=
    Early.big (by decide : 21100000 < b)
  have h : Early b (8 ^ maxCount * gainBudget) :=
    (h₁.map (fun n x => 8 ^ n * x)).ap h₂
  exact h.lt_big.mono fun x => x.le

open scoped Ep.Zoom in
/-- Epochs equipped with all ingredients. -/
theorem kit : Usually Kit := by
  generic e =>
    have hb : Ep.BeamOK := demand% Ep.beamOK
    exact {
      toDesigned := hb.toDesigned
      pricing := demand% pricing
      cells := demand% priceCells
      firing := demand% firing
      master := demand% Master.solution
      gates := demand% Ep.gateTwist
      relay := demand% Ep.relayTwist
      scatter := demand% scatterLaw
      split := demand% Ep.splitGood
      root _ _ x | ⟨c, _, hx⟩ => Ep.Cell.view_sub c x hx
      reg := inferInstance
      budget := demand% budget
    }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
