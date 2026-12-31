module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledWire
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Fits

-- internal

/-!
# The installed nominal wire is an allowed restoration
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Kit installation meets the conditions of Transmit for restoring a wire. -/
public theorem tx_choice : Usually (
    ∀ p : ℋ Port, Ev (board.IsWire p) → TxChoiceOK p (poly p) (seed p)) := /-impl-/
  Kit.Shop.Material.usually.mono fun _ _ => Kit.Shop.Cable.final_choice

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
