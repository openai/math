module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
public import Mathlib.Data.Nat.Prime.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta.Sharp

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

/-- The rate with Z = 0 for rational primes (the zeta contribution). -/
theorem rate_primes : Rate (fun n ↦ if n.Prime then 1 else 0) 0 0 1 0 := by
  exact Zeta.primes_rate

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
