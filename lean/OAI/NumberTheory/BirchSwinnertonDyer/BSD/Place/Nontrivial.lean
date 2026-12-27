module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-! Nontriviality of the indexing type of places. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

instance Place.nontrivial_rat : Nontrivial (Place ℚ) :=
  ⟨.finite (⟨2,Nat.prime_two⟩ : Nat.Primes), .infinite (), nofun⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
