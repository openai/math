module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SharpAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.SharpComparatorImpl

/-!
# Sharp estimates for abelian varieties
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

public theorem sharp_spec : BSDSpec.Trace.SharpAV := by
  exact sharp_pf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
