module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car.Local

/-!
# No shifts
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

/-- Identity summands; available on every wire. -/
def Track.plain (w : α.pos → B.R.B)
    (h : ∀ i, Bundle.BoundedSlopes (w i)) : Track B α where
  tag _ := Unit
  finite _ := inferInstance
  st := {
    block := fun i _ => w i
    sum := fun i => {
      obj := w i
      incl := fun _ => aid _
      proj := fun _ => aid _
      diag := fun _ => Mor.aid_seq _
      off := fun g => (g (Subsingleton.elim ..)).elim
      ext_out := fun g => by simpa using g ()
    }
    bounded := h }

theorem Track.plain_wire (w : α.pos → B.R.B)
    (h : ∀ i, Bundle.BoundedSlopes (w i)) (i) :
    (Track.plain (B := B) w h).st.sum.wire i = w i := rfl

variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}
namespace Car
variable [Compatible B.R] [Finite L] [Finite I]
variable {x : Car B L I α β} {d : x.Seat N} {p : Nat.Primes}

/-- Thus also the interpretation without shifts agrees with untagged prices. -/
theorem at_zero (h : x.ValidAt p d)
    (ho : d.inp = 0) (hq : d.out = 0) (i : X.world p) :
    x.localTag X p i d =
      (X.localD p i).token ((x.Pg p).ports d.src) ((x.Qg p).ports d.tgt)
        d.format d.score (x.spec p) := by
  have e : (fun l j => atPlace (post B p) (x.print l j)) =
      fun l => stamp (x.Pg p).base (x.Qg p).base (x.spec p l) :=
    funext fun _ => funext fun _ => x.P.show_print ..
  erw [localTag, e]
  rw [Ticket.charge, ho, hq]
  have hp := x.P.l_fit X.law (post B p) i
  have hq := x.Q.l_fit X.law (post B p) i
  exact dictionary (X.localD p i)
    ((x.Pg p).cipher _ (X.localD p i).law hp hp _)
    ((x.Qg p).cipher _ (X.localD p i).law hq hq _)
    ⟨x.P.bounded, x.Q.bounded, h.scores, h.runs⟩

end Car
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
