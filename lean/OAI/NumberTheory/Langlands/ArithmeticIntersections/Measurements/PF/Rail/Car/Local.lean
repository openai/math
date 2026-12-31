module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Boost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Choir

/-!
# Interpretation by shifted lattice sums
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal
open Arith Clips Folio
open scoped PrimeCentral

variable {B : Base} {N L I S : Type} {α β : Shape}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}

namespace Car
variable {x : Car B L I α β} {d : x.Seat N} {p : Nat.Primes}
variable [Compatible B.R] [Finite L] [Finite I]

theorem at_shift (h : x.ValidAt p d) (X : Roster B N) (i : X.world p)
    {P Q}
    (hp : Piles.Fitting (X.localD p i).toPrice Bundle.BoundedSlopes P d.inp)
    (hq : Piles.Fitting (X.localD p i).toPrice Bundle.BoundedSlopes Q d.out) :
    Legal (C := (B.prime p).L) Bundle.BoundedSlopes (P.ports d.src) (Q.ports d.tgt)
      d.format d.score (fun l => switch (x.Pg p) (x.Qg p) P Q (x.spec p l)) ∧
    x.localTag X p i d =
      (X.localD p i).token (P.ports d.src) (Q.ports d.tgt) d.format d.score
        (fun l => switch (x.Pg p) (x.Qg p) P Q (x.spec p l)) := by
  have e : (fun l j => atPlace (post B p) (x.print l j)) =
      fun l => stamp (x.Pg p).base (x.Qg p).base (x.spec p l) :=
    funext fun _ => funext fun _ => x.P.show_print ..
  erw [localTag, e]
  exact boosted_token _ _ _ _ _ (x.P.l_fit X.law _ i) (x.Q.l_fit X.law _ i) hp hq
    ⟨x.P.bounded, x.Q.bounded, h.scores, h.runs⟩

end Car
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
