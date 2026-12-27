module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Cert

/-!
# Contact bank
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

/-- The market for locally constant profiles. -/
def urn (p : Nat.Primes) : Ramp.Market (Prof p) where
  mass := wd
  touch f g M E := Purse f g M ∧ tip f g = E

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
