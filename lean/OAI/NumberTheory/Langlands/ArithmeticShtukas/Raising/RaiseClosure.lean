module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Initial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Kit.Valid
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Choose

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

public theorem Raising.proved [Serre.Available.{0}] [Brew] : Raising where
  raise close patch law sep h := by
    obtain ⟨k⟩ := Slots.Raise.kit close patch law sep h
    exact k.done

end OAI.NumberTheory.Langlands.ArithmeticShtukas
