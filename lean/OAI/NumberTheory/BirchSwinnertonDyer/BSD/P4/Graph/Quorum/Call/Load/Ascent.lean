module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Songbird

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake.Landing

/-!
# Ascent through the marked vertical complex
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Load

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] {Q : Quorum B Y ι}
variable {s : Soundings} {S : Finset Nat.Primes} {h : Q.Call s S} (k : h.Load)

theorem through_wake (ℓ : Nat.Primes) (a : (k.whistle ℓ).Heard) :
    k.verse.Sonorous := by
  exact Wake.sonorous_impl k ℓ a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Load
