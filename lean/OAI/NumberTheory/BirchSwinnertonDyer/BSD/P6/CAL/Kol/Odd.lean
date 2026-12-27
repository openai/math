module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.End

/-! # Odd Sha calculation on the calibrating pair -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

theorem odd (p : Nat.Primes) (hp : 2 < p.val) :
    (∀ c : (E 1).Sha, p.val • c = 0 → c = 0) ∧
    (∀ c : (E 7).Sha, p.val • c = 0 → c = 0) := by
  exact odd_impl p hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
