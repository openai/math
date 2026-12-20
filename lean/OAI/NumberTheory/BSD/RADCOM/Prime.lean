module
public import Mathlib.Data.Nat.Prime.Defs

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM

/-- Supply the characteristic parameter, as in RankCircuits.Place. -/
scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

end OAI.NumberTheory.BSD.RADCOM
