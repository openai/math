module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PrimeProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups

/-!
# Prime aperture & scalar loss API via arithmetic and aperture
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable [Arith.HaveCanSpec] [∀ R : Arith, R.GroupingKit]

theorem prime_slot_api [ApertureTheory] : PrimeSlotAPI :=
  primeSlotAPI fun h => h.canSpec

theorem slot_loss_api [PrimeSlotAPI] [Arith.ReadKit] : SlotLossAPI :=
  slotLossAPI_of_prism fun _ => Arith.ReadKit.has_prismatic _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
