module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CindersSummons.Cinders
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CeramicClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Story.Cinders

/-!
Closure for CindersSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

attribute [local instance] agenSummons ceramicSummons

theorem cindersSummons : CindersSummons := by
  exact {
    burnished := fun sep σ run =>
      (run.cinders sep (AgenSummons.manor run) (σ.ice run)
        (CeramicSummons.vitrified σ run) (AgenSummons.colors σ run)).1
    greve := fun sep σ run =>
      (run.cinders sep (AgenSummons.manor run) (σ.ice run)
        (CeramicSummons.vitrified σ run) (AgenSummons.colors σ run)).2 }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
