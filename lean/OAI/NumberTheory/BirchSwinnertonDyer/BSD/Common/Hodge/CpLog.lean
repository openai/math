module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CpBase

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

lemma cp_log_theorem (p : Nat.Primes) : CpLogTheorem p := by
  exact CpTransfer.of_base (BSD.P6.LocalEps.cpBase p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
