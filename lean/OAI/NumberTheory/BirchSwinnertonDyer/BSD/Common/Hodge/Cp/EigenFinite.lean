module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TateVanishing

/-!
A cyclotomic eigencharacter in Cp has finite order.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

lemma Cp.eigen_finite {p : Nat.Primes}
    (η : Gp p →* ℚ_[p]) (hη : ∀ g, cyc ℚ_[p] p g = 1 → η g = 1)
    {x : Cp p} (hne : x ≠ 0) (hx : ∀ g, g • x = η g • x) :
    ∃ m : ℕ, 0 < m ∧ ∀ g, η g ^ m = 1 := by
  exact Cp.eigen_finite_open ⊤ isOpen_univ η hη hne (fun g _ => hx g)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
