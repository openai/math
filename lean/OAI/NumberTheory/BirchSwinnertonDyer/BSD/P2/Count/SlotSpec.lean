module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Proof.Slot

/-!
# Local counting calculation
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Count

theorem slot_realization {σ : Scale} (c : Coords σ) (F : Level) (v : Place F) (h d : ℝ)
    (I : Index) : SlotRealization c F v h d I := by
  exact Proof.slot_realization c F v h d I

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
