module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.TokenDress

/-!
# Pointwise linking at a spot
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {o : OrdFrame} {p : Nat.Primes}

open Epoch

namespace Lantern
variable (j : Lantern p) (B : Belt (Draw j.n))
abbrev Image (X : Lab finiteKit) := Draw j.n → j.ear.r.Clip (fun _ => X)
variable {X Y Z : Lab finiteKit}

def Bright {j : Lantern p} (x : j.Image X) := ∀ d, j.ear.r.Tame (fun _ => 1) (x d)
abbrev frame (x : j.Image X) := j.w.spot j.k B X x
abbrev whirl (f : Wheel) (x : j.Image X) : j.Image (f.page X) := fun d => f.spin X (x d)
abbrev portrait (f : Wheel) (x : j.Image X) := j.frame B (j.whirl f x)

variable {j} {x : j.Image X} {y : j.Image Y} {z : j.Image Z}

lemma Bright.whirl (hx : Bright x) (f) : Bright (j.whirl f x) := fun d => f.tame _ (hx d)

lemma wire_seq {s t u : Bank j.n} (g : GA s t) (h : GA t u) (a) :
    j.wire (g ≫₉ h) a = j.wire h (j.wire g a) := by
  change j.S.act (j.L.sensor.iso _) _ = _
  erw [SGFun.iso_seq,LMS.act_trans]
  rfl

variable (J : j.Shines)
include J

lemma Shines.step (g : Gate X Y) (hy : Bright y)
    (h : ∀ d, pull (fun _ => g.toEquiv) (y d) = x d) :
    j.wire (B.gate g) (j.frame B x) = j.frame B y := by
  rw [← funext h]
  exact J.scans.gate_spot B g hy


lemma Shines.duet (hx : Bright x) (hy : Bright y) :
    j.wire (B.mul X Y) (j.couple (j.frame B x) (j.frame B y)) =
      j.frame B (X := X.prod Y) (fun d => bothClip (x d) (y d)) := by
  unfold wire couple
  erw [← LMS.act_trans]
  exact J.scans.mul_spot B X Y hx hy

lemma Shines.merge (g : Gate (X.prod Y) Z) (hx : Bright x) (hy : Bright y) (hz : Bright z)
    (h : ∀ d, pull (fun _ => g.toEquiv) (z d) = bothClip (x d) (y d)) :
    j.wire (B.mul X Y ≫₉ B.gate g) (j.couple (j.frame B x) (j.frame B y)) = j.frame B z := by
  rw [wire_seq,J.duet B hx hy]
  exact J.step B g hz h

lemma Shines.split (s : Slice) (ok : s.OK j.n) (hx : Bright x) :
    j.wire (B.mul _ _ ≫₉ B.gate (splice s ok X)) (j.couple
      (j.portrait B (Rollup s.lhs j.n) x) (j.portrait B (Rollup s.rhs j.n) x)) =
      j.portrait B (Rollup s.total j.n) x := by
  refine J.merge B _ (hx.whirl _) (hx.whirl _) (hx.whirl _) (fun d => ?_)
  simp only [whirl,Rollup,Wheel.mono_spin]
  exact echo_sum_pull _ _ (Slot.combine s ok)
    (fun _ w i => Slot.join_ok s ok w.1 w.2 (.inl i))
    (fun _ w i => Slot.join_ok s ok w.1 w.2 (.inr i))

end Lantern
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
