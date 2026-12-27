module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.PhiSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.PhiImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

theorem phi_exists (p : Nat.Primes) : ∃ F, IsPhi p F := by
  exact phi_exists_impl p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR
