module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FloorBox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.Scans.FrescoPlus

/-!
# Raw digits on one column
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements PosModel Digit

namespace Wheel

@[implicit_reducible] def idler : Wheel where
  lane := Unit
  page X := X
  read _ := ⟨fun x _ => x, fun f => f (), fun _ => rfl, fun _ => rfl⟩

lemma spin_idler {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
    (X : Lab finiteKit) (x : r.Clip (fun _ => X)) :
    idler.spin X x = x := by
  funext s
  rw [spin_eq]; erw [iSup_unique (ι := Unit)]
  exact State.pull_id _

end Wheel

namespace Spool

variable {p : Nat.Primes} {N : Type} {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]
lemma idle_join (P : Spool) (L : LabelCat C Floor) [L.Law] (X Y : Lab finiteKit) :
    P.single.serial Wheel.idler L X Y = (P.single.wire L).mulIso X Y := by
  have e : Wheel.idler.join X Y =
      (GA.id (G := finiteKit.groupoid) (X.prod Y)) :=
    Lab.Gate.ext fun _ => rfl
  rw [Belt.serial,e]
  erw [SGFun.iso_id, Row.Iso.trans_refl]
  rfl

lemma idle_gate {X Y : Lab finiteKit} (g : Lab.Gate X Y) :
    Wheel.idler.gate g = g := Lab.Gate.ext fun _ => rfl

variable [VerticalSystem] [Nontrivial N]

variable (P : Spool)

/-- Raw physical digit model: the fresco at a single rate, without
drawer rescaling. -/
abbrev solo (w : Stand L r) (k : w.film.price.Recovery) :=
  w.fresco k P.single Wheel.idler (fun _ => 0)

omit [VerticalSystem] in
lemma gain :
    Wheel.idler.size * P.single.watts (fun _ => 0) = P.rate := by
  simp [Wheel.size,Wheel.idler,Belt.watts, finsum_eq_sum_of_fintype]

variable [PacketAPI] [PeriodAPI] [Digit.RowAPI]
variable {w : Stand L r} {k : w.film.price.Recovery}
variable (scan : w.Scans k)

include scan

lemma solo_valid : (P.solo w k).Valid P.rate := by
  rw [← P.gain]
  exact scan.fresco_valid ..

variable (D : ALab finiteKit) [PPower p D]

lemma solo_show {U : DShell p D} (hU : Stony U)
    {x : r.Clip (fun _ => D)} (hx : r.Etch x (rescale 0 U)) :
    (P.solo w k).read D U = P.emit D.lab w k x := by
  refine (scan.fresco_show _ _ _ D hU (fun _ => hx)).trans ?_
  simp only [Stand.printWheel,Wheel.spin_idler]
  rfl

lemma Splice.solo_division {P Q R : Spool}
    (e : Splice P Q R) {U : DShell p D} (hU : Stony U) :
    k.S.act (e.link D.lab L)
      (k.S.mul ((P.solo w k).read D U) ((Q.solo w k).read D U)) = (R.solo w k).read D U := by
  have h := r.rub_rubbed 0 hU
  rw [P.solo_show scan D hU h.etch, Q.solo_show scan D hU h.etch,
    R.solo_show scan D hU h.etch]
  exact e.division D.lab scan h.tame

end Spool
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
