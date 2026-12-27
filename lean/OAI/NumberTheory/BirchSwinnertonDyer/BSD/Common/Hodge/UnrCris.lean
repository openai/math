module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodRings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Unramified

/-!
# Unramified constants
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

lemma maxUnr_mem_crisPlus (p : Nat.Primes) {x : PadicAlgCl p}
    (hx : x ∈ maxUnr p) :
    algebraMap _ (BDR p) x ∈ BDR.crisPlus p := by
  exact BDR.maxUnr_crisPlus hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
