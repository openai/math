module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitActiveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicLink -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelayCheck -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicSharp

-- internal

/-!
# Active relay lines

Transmission result of Logic.1–2. See `Logic.Sharp`
for the final transmission estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

/-- Each valid installed relay line has active transmission, with
central operator. -/
public theorem active :
    Usually (∀ L : ℋ Line, Good L → Installed L.layout → ActiveLine L) := /-impl-/
  (ladder.and kit).mono fun ⟨_, _⟩ _ g i => Stocked.active ⟨g.pass, i⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
