module
public import OAI.NumberTheory.HeckeWeil.Flats.Wire

/-! Bundle a guess type and its encoding. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

structure Bank where
  α : Type
  [bus : Bus α]
  [pins : Finite (Pin α)]
  [fin : Fintype α]
  [ready : Ready α]

attribute [instance] Bank.bus Bank.pins Bank.fin Bank.ready

end OAI.NumberTheory.HeckeWeil.Flats.Speed
