module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FliesSummons.Flies
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.LuftClosure

/-!
Closure for FliesSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

attribute [local instance] agenSummons

theorem fliesSummons : FliesSummons := by
  constructor
  intro _ _ _ _ _ _ _ F _ _ S B p l y I U m t _ g s f Flt c μ x D ι _ _ a run
  exact Arena.surely_flies c.mood.charter (AgenSummons.manor run).toEstate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
