module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat.SeatCast

/-!
# Literal sample register divisions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog] [VerticalSystem]
variable {U : UFrame ℕ} {p : Nat.Primes} {T : PlaceTower}
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}

namespace Seat
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
variable (r : Seat T U p S)
variable {K : LabelKit} {o : Loom K} {c : Crown U o.proto} {σ : Script K}
variable {E : Finset Nat.Primes} {sched : Story.Schedule}

variable {a : Tailor o c σ}

lemma joins (d : Slice) (A : Lab K) :
    o.grid.join (r.proto o c) d A =
    (r.rig.mulIso _ _).trans (r.rig.iso (tie o c d A)) :=
  r.proto_zip _

lemma combines {A} {x : ∀ t, S ((r.regs o c t).row A)} {y}
    (h : ∀ t, r.Sees (y t) (x t)) (k : Crop o c y) (d) :
    o.grid.Combines (r.proto o c) x d := by
  erw [Grid.Combines,r.joins,LMS.act_trans]
  exact r.unique (r.wire _ (r.duo (h _) (h _)) (r.sky (k d))) (h _)

variable (hp : p ∈ E) (w : a.Ready T E sched)
include w

lemma combines_anchor [S.Pure] [TestAPI] (A) (z) (d) :
    o.grid.Combines (r.proto o c) (fun t => (r.performance a t).anchor A z) d := by
  rw [Grid.Combines,Grid.join,LMS.act_trans]
  have v := r.rail o w.on
  erw [v.mul,v.push]; rfl

include hp

lemma combines_sample (i) (d) :
    o.grid.Combines (r.proto o c) (fun t => (r.performance a t).sample i) d :=
  r.combines (fun t => r.plays_sample hp w t i) (w.crop_sample hp i) d

lemma combines_shot (i h) (d) :
    o.grid.Combines (r.proto o c) (fun t => (r.performance a t).shot i h) d :=
  r.combines (fun t => r.plays_shot hp w t i h) (w.crop_shot hp i h.val h.prop) d

end Seat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
