module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PorcelainSummons.Porcelain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CindersClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Art

/-!
Closure for PorcelainSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

attribute [local instance] agenSummons cindersSummons

theorem porcelainSummons : PorcelainSummons := by
  exact ⟨fun sep σ run =>
    Arena.to_porcelain run (AgenSummons.manor run) (σ.ice run)
      (CindersSummons.burnished sep σ run)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
