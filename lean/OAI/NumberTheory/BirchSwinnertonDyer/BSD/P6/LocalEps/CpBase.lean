module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.CpTransfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Wheel.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


theorem cpBase (p : Nat.Primes) : CpBaseTheorem p := by
  exact Wheel.answer p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
