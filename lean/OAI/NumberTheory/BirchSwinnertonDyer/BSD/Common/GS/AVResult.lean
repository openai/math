module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVWeil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVCalculation

/-!
# Frobenius on abelian varieties

Weight and semisimplicity, and rational degree data.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable {k : Type} [Field k] [Finite k]

theorem nonempty_avWeil (A : GS k) [A.IsAV] : Nonempty (AVWeil A) := by
  exact (avCalculation A).result

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
