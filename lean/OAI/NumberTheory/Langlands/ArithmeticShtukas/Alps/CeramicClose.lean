module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CeramicSummons.Ceramic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Art

/-!
Closure for CeramicSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

attribute [local instance] agenSummons

theorem ceramicSummons : CeramicSummons := by
  exact {
    vitrified := fun σ run => Arena.to_vitrified (AgenSummons.manor run) (σ.ice run)
    ceramic := fun σ run => Arena.to_ceramic (AgenSummons.manor run) (σ.ice run) }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
