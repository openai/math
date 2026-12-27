module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Verse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Strophe


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)

variable [Palette]

open Brand
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

theorem verse_plain_deep (τ : Branch p) (o : Gauge) {t : ℕ} [NeZero t]
    {d : ℤ} (ha : Fits p d t)
    (ht : ∃ q : Primes, q.val ∣ t ∧ q ≠ p) :
    refE.Verse (vane (sign τ)) p (wind τ) (arena p t)
      (sqr (sign τ) * factor (cyclic τ) o * interval τ d) (plain τ o d t) := by
  exact Song.strophe o ha ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
