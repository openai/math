module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Coupon

/-!
# Voucher from measured motion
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

namespace Car
variable (x : Car B L I α β)
variable (F : Format S I) (z : x.Layout S)

structure Standing : Prop where
  scores : F.LocalSum z.core.score
  runs : x.Runs z.core.tin z.core.tout

variable (g : S → Apt N)
abbrev seat (z : x.Layout S) : x.Seat N := Ticket.make F g z

abbrev expand := Flex.expand z
abbrev hall := Flex.arena x.a x.b F
abbrev fromPorts := x.P.g.ports 0
abbrev toPorts := x.Q.g.ports 0

variable {x F z}

theorem Standing.valid (h : x.Standing F z) :
    x.Valid (x.seat F g z) :=
  ⟨h.runs, h.scores.map _⟩

theorem Standing.legal (h : x.Standing F z) :
    Legal (C := arena B) Bundle.BoundedSlopes
      (x.fromPorts.retime (x.expand z).tin) (x.toPorts.retime (x.expand z).tout)
      (x.hall F) (x.expand z).score x.print :=
  ⟨x.P.bounded, x.Q.bounded, z.scores h.scores, fun l => z.runs _ _ (h.runs l)⟩

variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}

variable (x F z) in
structure Visits (p : Nat.Primes) : Prop where
  scores : F.LocalSum z.core.score
  runs : x.RunsAt p z.core.tin z.core.tout

theorem Visits.validAt {p} (h : x.Visits F z p) :
    x.ValidAt p (x.seat F g z) :=
  ⟨h.runs, h.scores.map _⟩

theorem Visits.legal {p} (h : x.Visits F z p) :
    Legal (C := (B.prime p).L) Bundle.BoundedSlopes
      (x.fromPorts.retime (x.expand z).tin) (x.toPorts.retime (x.expand z).tout)
      (x.hall F) (x.expand z).score (fun l j => atPlace (post B p) (x.print l j)) := by
  have e : (fun l j => atPlace (post B p) (x.print l j)) =
      fun l => stamp (x.Pg p).base (x.Qg p).base (x.spec p l) :=
    funext fun _ => funext fun _ => x.P.show_print ..
  erw [e]
  exact ⟨x.P.bounded, x.Q.bounded, z.scores h.scores, fun l => z.runs _ _ (h.runs l)⟩

variable {E : Finset Nat.Primes}

variable (x F z) in
/-- Motion for measured background. -/
structure Trip (w : Nat.Primes → x.Layout S) (o : Outside B E) : Prop where
  standing : x.Standing F z
  visits : ∀ p ∈ E, x.Visits F (w p) p
  centered : Centered E z w
  budget : x.Funded o.D

namespace Trip
variable {o : Outside B E} {w : Nat.Primes → x.Layout S}

theorem coupon (h : x.Trip F z w o) :
    Coupon o x.fromPorts x.toPorts (x.hall F) x.print
      (x.expand z) (fun p => x.expand (w p)) :=
  ⟨h.standing.legal, fun p hp => (h.visits p hp).legal,
    h.centered.map Flex.expand, print_budget h.budget o.bounded⟩

variable [Finite I]

theorem redeemed [Finite L] [Nontrivial N] (h : x.Trip F z w o)
    (k : E.Nonempty) (s : Station X) (d : ℝ) :
    ∃ y : Settlement X (.standard k) L,
      y.voucher.shift ((cost X o + E.card * d) / E.card : ℝ) =
        (X.generic.ofTrial ((h.standing.valid g).play.paint ((E.card : ℝ)⁻¹).toNNReal)).shift d ∧
      y.payment s = (fun p i => x.localTag X p i (x.seat F g (w p))) := by
  obtain ⟨a, b, n⟩ := exists_pair_ne N
  let v : Apt N := ⟨a, b, n⟩
  let G := Flex.home x.a x.b v g
  have fmt (u : x.Layout S) :
      (x.expand u).format (x.hall F) G = (x.seat F g u).framed := u.format F v g
  refine ⟨h.coupon.settlement X G k, ?_, ?_⟩
  · erw [h.coupon.voucher, Scene.ofTrial_eq, Scene.ofTrial_eq]
    simp only [Coupon.center, Trial.paint]
    rw [fmt]
    rfl
  · funext p i
    rw [Coupon.payment, fmt]
    rfl

end Trip
end Car
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
