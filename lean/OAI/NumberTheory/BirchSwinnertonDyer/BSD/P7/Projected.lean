module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Log
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.ProjectedImpl

/-!
# Nonvanishing in the right half-plane

Covariant Hasse–Weil Euler product of an abelian variety over ℚ,
also with complex endomorphism idempotent. Taking the direct route
via the smooth-test estimate.
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open BSD.Common CategoryTheory
open scoped TensorProduct

theorem av_log (A : AV ℚ) : ∃ f, IsLog A.euler.L f := by
  exact av_log_pf A

theorem projected_log (A : AV ℚ) (e : ℂ ⊗[ℤ] End A.toGS)
    (he : IsIdempotentElem e) :
    ∃ f, IsLog (A.projEuler e).L f := by
  exact projected_log_pf A e he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
