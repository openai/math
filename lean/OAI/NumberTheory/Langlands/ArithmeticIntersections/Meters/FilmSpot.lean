module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanAPI
public import OAI.NumberTheory.Langlands.SGBasic

/-!
# Belt-level realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Epoch
variable {p : ℕ} [Fact p.Prime] {N I : Type} [Finite I] {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C (Shelf I)} [L.Law]

variable (B : Belt I)

def Belt.wire (L : LabelCat C (Shelf I)) [L.Law] :
    SGFun finiteKit.groupoid (Row.core L.cat) :=
  B.functor.seq L.sensor

namespace Stand
variable (w : Stand L r) (k : w.film.price.Recovery)

-- Argument order depends on section
def spot (B : Belt I) (X : Lab finiteKit) (x : I → r.Clip (fun _ => X)) :
    k.S ((B.wire L).row X) :=
  w.mark k (B.register X) (belt B X x)

namespace Scans

variable {w k} (s : w.Scans k)
include s

lemma rank_spot (X : Lab finiteKit) {x : I → r.Clip (fun _ => X)}
    (hx : ∀ i, r.Tame (fun _ => 1) (x i)) :
    rk (w.spot k B X x) = 0 :=
  s.rank _ (Tame.belt B X hx)

lemma dist_spot (X : Lab finiteKit) {x y : I → r.Clip (fun _ => X)}
    (hx : ∀ i, r.Tame (fun _ => 1) (x i)) (hy : ∀ i, r.Tame (fun _ => 1) (y i)) {v : I → ℝ}
    (h : ∀ i, r.Curve (fun _ => 1) (x i) (y i) (v i)) :
    dist (w.spot k B X x) (w.spot k B X y) ^ 2 = ∑ᶠ i, (B.spool i).rate * v i :=
  s.dist_sq _ (Tame.belt B X hx) (Tame.belt B X hy) (Curve.belt B X h)

lemma gate_spot {X Y : Lab finiteKit} (g : Lab.Gate X Y)
    {y : I → r.Clip (fun _ => Y)} (hy : ∀ i, r.Tame (fun _ => 1) (y i)) :
    k.S.act ((B.wire L).iso g) (w.spot k B X (fun i => pull (fun _ => g.toEquiv) (y i))) =
      w.spot k B Y y := by
  refine s.gate (B.gate g)
    (Tame.belt B X (fun i => (hy i).pull _)) (Tame.belt B Y hy) ?_
  exact (B.mark_gate g).ae.mono fun t h => by
    rw [funext h]
    exact congrFun (pull_gate_belt B X Y g y) t

lemma mul_spot (X Y : Lab finiteKit)
    {x : I → r.Clip (fun _ => X)} {y : I → r.Clip (fun _ => Y)}
    (hx : ∀ i, r.Tame (fun _ => 1) (x i)) (hy : ∀ i, r.Tame (fun _ => 1) (y i)) :
    k.S.act ((B.wire L).mulIso X Y) (k.S.mul (w.spot k B X x) (w.spot k B Y y)) =
      w.spot k B (X.prod Y) (fun i => bothClip (x i) (y i)) := by
  have h := k.S.act_trans
    (L.sensorMul (B.register X) (B.register Y)) (L.sensorMap (B.mul X Y))
    (k.S.mul (w.mark k _ (belt B X x)) (w.mark k _ (belt B Y y)))
  rw [s.prod _ _ (Tame.belt B X hx) (Tame.belt B Y hy)] at h
  refine h.trans ?_
  refine s.gate (B.mul X Y)
    ((Tame.belt B X hx).pair (Tame.belt B Y hy)) (Tame.belt B (X.prod Y)
      (fun i => (hx i).pair (hy i))) ?_
  exact (B.mark_mul X Y).ae.mono fun t h => by
    rw [funext h]
    exact belt_pair ..

lemma blank_spot (X : Lab finiteKit) :
    w.spot k B X (fun _ => r.blank) = 0 := by
  have h : belt B X (fun _ => (r.blank : r.Clip (fun _ => X))) = r.blank := by
    simpa only [blank_eq, oven_zero, Pi.zero_apply] using r.belt_heat B X 0
  rw [spot, h]
  exact s.blank _

end Scans
end Stand
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
