module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.FilmDiary
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Supply

/-!
# Slotarithmetics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas


open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)

open Slot
variable [VelocityKit.{0}]

def Diurnal : Prop :=
  ∀ d h a, ∃ r,
    Slot.Supply.{0} r (W.scope d h) a ∧
    r.admits (W.o d h).vox (diary (W.cantata d h))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
