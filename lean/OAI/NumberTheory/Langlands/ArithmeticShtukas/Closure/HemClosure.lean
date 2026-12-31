module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Cache
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.HemProof

/-!
# Annual signs at the unit
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure

open LatticeModifications Icarus

theorem hemKit : HemKit := by
  exact { one a _ _ _ s _ w := annualOne w a s }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure
