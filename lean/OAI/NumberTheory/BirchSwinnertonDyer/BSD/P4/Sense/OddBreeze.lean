module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Wind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WindBreeze

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.More
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BreezeAccess

/-!
# Unary wire to sensor

Comparison at sections between the original arithmetic wire and the unary
coefficient sensor. See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through` for its action on slots (`flash`).
Here the axis direction is the physical axis, not the pool/name.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)

/-- Compatibility of wind operators with the unary wire. -/
theorem wind_breeze {d} (f : R.OSat S.dir d) :
    S.breeze.Rel f (S.wind 1 f) := by
  rw [breeze_eq]; exact S.breezeCore_rel f _ (S.gust_agree () f) _ (S.wind_base f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
