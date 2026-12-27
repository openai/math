module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TateVanishing

/-! Constants in B_dR. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

theorem fixed {p : Nat.Primes} (K : Base p) {x : BDR p} (h : ∀ g, K.iota g • x = x) :
    ∃ y : K, algebraMap _ _ y = x := by
  exact fixed_impl K h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR
