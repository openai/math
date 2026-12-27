module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Song
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Brisk

/-! # Vertical elimination on soundings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4

open P3.Paired Rec Shore

namespace Soundings

variable {R : P2.Realization} {s : Soundings} {S : Finset Nat.Primes}
variable {x : Pair (Shore R) ℤ}

theorem Brisk.stable (h : s.Brisk x) (e : Seas x S) : Stable x.blocks (s.pin S) where
  tidy := s.pin_tight S
  spends k i p := by
    simpa using (h.stream k i).depth (e.get k i) p

theorem shift_iff {t u} : Shift x t u ↔ t ≤ u ∧ Along x.blocks t u :=
  ⟨fun h => ⟨h.le,h.get⟩, fun ⟨l,m⟩ => ⟨l, fun k i => by
    rw [riff, Blocks.sub_get]
    exact (m k i).sub ((Along.basic l) k i)⟩⟩

end Soundings

namespace Basin
open Soundings

variable {S : Finset Nat.Primes} (B : Basin) {Y : Primary}
    (hx : Guarded S) (hy : Entry S Y)
    {s : Soundings}

include hx hy in
lemma seas_of : Seas (B.pair Y) S :=
  B.delta_in hx hy

lemma pin_stable (h : s.Brisk (B.pair Y)) (hx : Guarded S) (hy : Entry S Y) :
    Stable (B.pair Y).blocks (s.pin S) :=
  h.stable (B.seas_of hx hy)

lemma stream_aim (h : s.Brisk (B.pair Y))
    (he : ∀ i, s.Stream (B.spotOld Y (tier Y) i) (i-1) i)
    (hn : ∀ i, s.Stream (B.spotNew Y (tier Y) i) i i)
    (j b i) :
    s.Stream (B.aim Y j b i) (b.idx i) (j.dst i) :=
  fun p d hd => B.aim_allows Y _ (fun k i => h.stream k i p d hd)
    (fun i => he i p d hd) (fun i => hn i p d hd) j b i

lemma shift_of (Y : Primary) {t u} (l : max t jetty + 7*T₀ ≤ u) :
    Shift (B.pair Y) t u :=
  shift_iff.mpr ⟨by linarith [le_max_left t jetty, T₀_pos], (B.chorus Y).fee l⟩

end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
