module

public import OAI.NumberTheory.BSD.C02.Slot
public import OAI.NumberTheory.HeckeWeil.G.Copies

/-! Rows and copy operations for `Slot` (records the same data as `Slots`). -/

@[expose] public section
open OAI.NumberTheory.HeckeWeil.G

namespace OAI.NumberTheory.BSD.C02.Slot

universe u

abbrev row (K : Slot) {I : Type u} : Row I := fun _ => K
abbrev slots (I : Slot) : Slots := .of I
abbrev ofSlots (I : Slots) : Slot := .of I
abbrev GLQ (I : Slot) := I.slots.GLQ

end OAI.NumberTheory.BSD.C02.Slot
