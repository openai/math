module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Common Brand Patch
open scoped PowerSeries.WithPiTopology
variable {p : Nat.Primes} {τ : Branch p}

/-- Rich twist on a cyclotomic branch. -/
public theorem hail : Signal (wind τ) where
  quiet q hq := wind_quiet τ (Finset.mem_singleton_self p) q
    (by simpa using hq)
  rich q hq :=
    rich_char_nat τ _ q.prop.one_lt _ (cyc_arithFrob (ratPlace q) hq)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
