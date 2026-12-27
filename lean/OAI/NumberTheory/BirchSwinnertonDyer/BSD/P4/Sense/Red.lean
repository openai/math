module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.OddBreeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BreezeRed

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.More

/-! # Reduction compatibility -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)
variable {n : ℕ}

/-- Compatibility of wind operators with reduction. -/
theorem wind_red (w : Wrd Unit) (h : n ≤ S.n) {d} (f : R.OSat S.dir d) :
    (S.red h w).Rel (S.red h w) (S.wind w f) ((S.withN n).wind w f) := by
  exact S.wind_red_aux w f h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
