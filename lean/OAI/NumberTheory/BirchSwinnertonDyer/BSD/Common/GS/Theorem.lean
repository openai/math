module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Crux


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open Hodge

theorem hasDivision {p : Nat.Primes} (K : Base p) (Y : GS K) [Y.IsSemiAV] :
    Y.HasDivision K (Y.lieChart K).toLinearMap := by
  exact Y.divisionImpl K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
