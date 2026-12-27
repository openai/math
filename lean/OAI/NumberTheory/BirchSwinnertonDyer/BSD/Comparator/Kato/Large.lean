module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.LengthLarge

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common

/-- Cyclotomic main conjecture at almost all primes. -/
public theorem large : BSDSpec.Kato.Large := by
  refine ⟨models, fun W _ m => ?_⟩
  obtain ⟨E,h⟩ := bridge W m
  exact E.large_claim.mono fun p hp => h p fun _ _ {_} _ _ => hp _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
