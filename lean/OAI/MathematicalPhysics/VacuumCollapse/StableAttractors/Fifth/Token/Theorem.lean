module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.CircuitLineTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Power -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicLink -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# All token suppliers active (Plant.4)

* `Linear`: definitions after tuning (linear token and programming rule).
* `API`: the contract verified here, including the ability to prescribe
  the **positive helicity component** to all orders nominally without
  sacrificing e.g. the covariance and cap properties.
* Proofs: `Check` (hardware legality); `Correction` (prescription);
  `Readout` (multiplier estimate); `Power` (graded inversion, programming).
  The latter takes the loaded DAC and relay line contracts as inputs;
  here we invoke those inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token

set_option autoImplicit false

open scoped Tactic.Generic

/-- Each token supplier in this layout operates as specified. -/
public theorem active : Usually (∀ t : ℋ Token, Valid t → Installed t.layout → Active t) := /-impl-/ by
  open Relay in
  generic e =>
    have : Ladder := demand% ladder
    have : Kit := demand% kit
    have checked := demand% Token.pass
    have line := demand% Relay.active
    have dac := demand% Dac.solution
    intro t v i
    have p := checked t v
    have i' : Installed (t.dac + t.line.layout) := i
    exact Loaded.active ⟨p, i, line _ p.chain.toGood i'.right, dac _ _ i'.left⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token
