module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat.SeatRail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Daylight

/-!
# Casting at any seat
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

def performance (a : Tailor o c σ) (t : PosReal) : Casting σ p S (r.regs o c t) where
  anchor A := r.scarlet (slot o c t A)
  sample i := r.read (a.sample i t)
  shot i h := r.read ((a.shot i t).glimpse p h.val)

variable (hp : p ∈ E) (w : a.Ready T E sched) (t : PosReal)

include w

lemma plays_anchor [TestAPI] (A) (z) :
    r.Sees (Gleam.red p (slot o c t A) z) ((r.performance a t).anchor A z) :=
  r.sees_line o w.on _ _

include hp

lemma plays_sample (i) :
    r.Sees (a.sample i t) ((r.performance a t).sample i) :=
  r.sees (w.afford hp i t)

lemma plays_shot (i) (h : NNReal) :
    r.Sees ((a.shot i t).glimpse p h.val) ((r.performance a t).shot i h) :=
  r.sees ((w.sailed i t).affordable (w.listed i t) hp h.prop)

lemma snow_sample (i) : Snow 0 ((r.performance a t).sample i) :=
  r.snow_read (w.afford hp i t)


lemma snow_shot (i) (h : NNReal) : Snow 0 ((r.performance a t).shot i h) :=
  r.snow_read ((w.sailed i t).affordable (w.listed i t) hp h.prop)

lemma shot_dist (i) (h h' : NNReal) :
    dist ((r.performance a t).shot i h) ((r.performance a t).shot i h') ^ 2 =
      t.val * σ.shots.mass i * (h.val - h'.val) ^ 2 := by
  refine r.square (r.plays_shot hp w t _ _) (r.plays_shot hp w t _ _)
    (Tendsto.mono_left ?_ r.sky)
  obtain ⟨k,_,_,tb,e⟩ := w.sailed i t
  apply ((tb.comp (sky_n U p)).mul_const _).congr'
  filter_upwards [(sky_n U p).eventually e, sky_shines U p,
    (sky_M U p).eventually (eventually_ge_atTop (h.val*k)),
    (sky_M U p).eventually (eventually_ge_atTop (h'.val*k))] with j q hj m m'
  specialize q j.ear.listener hp
  symm
  exact hj.scans.dist_sq (j.L.sensorRow _) (q.tame h.prop m)
    (q.tame h'.prop m') (q.travel h.prop h'.prop m m')

omit hp w in
lemma regs_mul (A B : Lab K) :
    (r.regs o c t).mulIso A B =
      (r.rig.mulIso _ _).trans (r.rig.iso (mix o c t A B)) :=
  r.proto_zip _

variable [TestAPI]

@[implicit_reducible] def preview : Preview a r.toLook t := by
  refine {
    X := fun A => S ((r.regs o c t).row A)
    dist := fun _ => dist
    P := (r.performance a t).play
    W := fun x α => r.Sees α x
    sample := r.plays_sample hp w t
    shot := r.plays_shot hp w t
    anchor := r.plays_anchor w t
    congr := r.congr
    length := r.square
    gate := by intro A B g x α β hx; exact r.wire _ hx
    prod := ?_
  }
  intro A B x y α β γ hx hy hg
  change r.Sees γ (S.act ((r.regs o c t).mulIso A B) (S.mul x y))
  erw [r.regs_mul, LMS.act_trans]
  exact r.wire _ (r.duo hx hy) hg

lemma correct :
    (r.performance a t).Correct r.v o.rate t :=
  w.OK hp t r.toLook (r.preview hp w t)

lemma daylight [S.Pure] : Daylight (r.performance a t) o.rate t where
  good := fun _ _ _ _ test => r.correct hp w t test trivial
  rail := (r.rail o w.on).pull (o.grid.part t)
  speed A := by
    have h := r.square_line o w.on (o.grid.part t A) 1 0
    rw [(r.rail o w.on).zero, sub_zero, one_pow, mul_one, o.rate_part] at h
    exact h
  shot := r.shot_dist hp w t

end Seat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
