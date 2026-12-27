module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Prices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mode
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Daylight.Daylight

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat Common.Hodge
open scoped Cut RootOrder

variable (R : Realization) [R.World] {I : Type} [Finite I]

/-- Phase readout used for refinement: place masks times masks of displayed time.
When c=p actual time via time marker; else actual time zero. -/
public noncomputable def ribbon [LinearOrder I] (c p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I))
    (s : SeatMode p) :
    Reel p R.b ((R.framem (c.val ^ n)).mat B) := by
  exact Daylight.reel R c p n B s

/-- Time and absolute Witt constants at the reserved window. -/
public noncomputable def wave [LinearOrder I] (p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I)) :
    SeatTone p →+* End (Rows p R.b ((R.framem (p.val ^ n)).mat B)) := by
  exact Daylight.signal R p n B

public theorem wave_read [LinearOrder I] (p : Nat.Primes) (n : ℕ)
    (B : AxBlock ℝ (Option I)) (s : SeatMode p) (x : SeatTone p) (D) {l} (e : PhaseBlock p l) :
    ((ribbon R p p n B s).read D l).e e ≫ (wave R p n B x).app D =
      (wave R p n B x).app D ≫ ((ribbon R p p n B s).read D l).e e := by
  exact congrArg (fun f : End (Daylight.V R p p n B) => f.app D) (Daylight.signal_commute R p n B s x e).eq

public theorem ribbon_cross [LinearOrder I] (c p : Nat.Primes) (n : ℕ)
    (B : AxBlock ℝ (Option I)) (s t : SeatMode p) (D)
    {l m} (e : PhaseBlock p l) (f : PhaseBlock p m) :
    ((ribbon R c p n B s).read D l).e e ≫ ((ribbon R c p n B t).read D m).e f =
      ((ribbon R c p n B t).read D m).e f ≫ ((ribbon R c p n B s).read D l).e e := by
  exact congrArg (fun g : End (Daylight.V R c p n B) => g.app D) (Daylight.cross R c p n B t s f e).eq

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
