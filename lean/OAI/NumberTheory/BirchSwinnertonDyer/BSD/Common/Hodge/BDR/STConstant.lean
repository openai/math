module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodRings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.STConstantImpl

/-! Unramified constants in Frac B_st. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

variable {p : Nat.Primes}

lemma mem_maxUnr_of_st_fraction {x : PadicAlgCl p} {y : BDR p}
    (hy : y ∈ st p) (hy' : y ≠ 0) (h : algebraMap _ _ x * y ∈ st p) : x ∈ maxUnr p := by
  exact maxUnr_impl hy hy' h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR
