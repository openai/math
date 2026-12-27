module

public import Mathlib.Data.Nat.Prime.Defs

namespace OAI.NumberTheory.BirchSwinnertonDyer

/-- Automatically synthesize primality for bundled primes. -/
public instance BSD.Common.primesFact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer
