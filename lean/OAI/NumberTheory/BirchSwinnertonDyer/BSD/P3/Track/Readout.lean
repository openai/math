module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Daylight.Daylight
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Ribbon

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat Common.Hodge
open scoped Cut RootOrder

variable (R : Realization) [R.World] {I : Type} [Finite I] [LinearOrder I]

public theorem ribbon_eq (c p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I))
    (s : SeatMode p) :
    ribbon R c p n B s = Daylight.reel R c p n B s := by
  rfl

public theorem wave_eq (p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I)) :
    wave R p n B = Daylight.signal R p n B := by
  rfl

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
