module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenSummons.Agen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Story.ManorClosure
import OAI.NumberTheory.Langlands.Estate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Story.ColorsClosure

/-!
Closure for AgenSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

theorem agenSummons : AgenSummons := by
  exact {
    manor := fun run => run.manor
    agen := fun run => run.agen_delay run.manor
    colors := fun σ run => run.colors (σ.ice run) }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
