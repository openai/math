module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar

/-!
# Legality checks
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

theorem mark_legal {C : Ac.{0}} [Tensor C] (g : C → Prop) {H : Type}
    (x : H × ℝ) (a : L → I) (s : I → ℝ) :
    Legal g .one .one (.single x) s (fun l => spot (a l) (aid _)) :=
  (Runnable.scalar ..).spot (.single ..) a

variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}

theorem payment_legal {r : Account} (d : Settlement X r L)
    {p} (hp : p ∈ r.E) :
    Legal (C := (B.prime p).L) Bundle.BoundedSlopes
      (d.A.retime (d.x p).tin) (d.C.retime (d.x p).tout)
      ((d.x p).format d.F d.a) (d.x p).score
      (fun l j => atPlace (post B p) (d.f l j)) :=
  { d.measured p hp with scores := (d.measured p hp).scores.map _ }

namespace Car

variable {x : Car B L I α β} {d : x.Seat N} {p : Nat.Primes}

theorem ValidAt.tag_legal (h : x.ValidAt p d) :
    Legal (C := (B.prime p).L) Bundle.BoundedSlopes
      ((x.Pg p).ports d.src) ((x.Qg p).ports d.tgt) d.framed d.charge
      (fun l j => atPlace (post B p) (x.print l j)) := by
  have e : (fun l j => atPlace (post B p) (x.print l j)) =
      fun l => stamp (x.Pg p).base (x.Qg p).base (x.spec p l) :=
    funext fun _ => funext fun _ => x.P.show_print ..
  erw [e]
  have r : Legal (C := (B.prime p).L) Bundle.BoundedSlopes
      ((x.Pg p).ports d.src) ((x.Qg p).ports d.tgt) d.format d.score (x.spec p) :=
    ⟨x.P.bounded, x.Q.bounded, h.scores, h.runs⟩
  exact ⟨r.source, r.target, (Flex.sites_score _ _).prod
    (r.scores.prod (Flex.sites_score _ _).neg), fun l =>
      (charge_ok d _ _ (r.allowed l)).runs⟩

end Car
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
