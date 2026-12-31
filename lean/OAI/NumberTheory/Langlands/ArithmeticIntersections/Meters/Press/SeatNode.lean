module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.SeatLook
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Receiver.Mic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SnowCall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Settlement
public import OAI.NumberTheory.Langlands.LabelCat.LabelSensor

/-!
# Seat from a sample playback
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements _root_.Filter Node Node.Raw
open scoped Ac PF.PrimeCentral _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {p : E} {T : PlaceTower}
variable (d : Press B) (e : (d.raw E).Sample p)

namespace Press

open Geometry.Langlands Probability.Langlands

variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] {R : Printer (d.raw E) L}
variable {D : Node.Console R p} (H : D.Playback)

open Lantern

abbrev Mic (s : Stock d.U) (a : Gleam p s) (x : D.site e (L.sensorRow s)) : Prop :=
  H.receiver.Hears e (R.sensor s) (fun j => a (d.bulb e j)) x

lemma snow_mic {s x y} {a b : Gleam p s}
    (hx : d.Mic e H s a x) (hy : d.Mic e H s b y)
    (h : ∀ᶠ j in (d.raw E).V.f, Snow (a (d.bulb e j)) (b (d.bulb e j))) : Snow x y := by
  apply displacement_eq _ _ (integrable_snow _)
  intro z
  refine tendsto_nhds_unique ?_ (hy.gap_lim (hx.sh z))
  refine ((continuous_snow_call z).tendsto _ |>.comp (hx.dist_lim hy)).congr' ?_
  exact h.mono fun _ hj =>
    (congrArg (fun μ => callPayoff μ z) hj).symm.trans (callPayoff_displacement ..)

lemma mic_all {s} {a : Gleam p s} {x}
    (hx : D.Link (R.sensor s) (d.draft p a) x) : ∃ y, d.Mic e H s a y := by
  obtain ⟨y,h,_⟩ := H.link_iff.mp hx
  exact ⟨_,h e⟩

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [VerticalSystem]
variable (hr : d.Ready) (hT : ∀ s, (d.c.X s).T = T)

@[implicit_reducible]
def usher : Seat T d.U p (D.site e) where
  toLook := d.view e hr hT
  rig := L.sensor
  Sees := d.Mic e H _
  base A := by
    have k := H.receiver.ref (R.sensor A) e
    refine k.congr (.of_forall fun j => ?_)
    exact congrArg _ (hr.ref A (seed e j))
  congr := fun h => h.congr'
  length := fun h k => tendsto_map'_iff.mpr (h.dist_lim k)
  snow := d.snow_mic e H
  duo {A B} _ _ _ _ hx hy := by
    refine (hx.mul hy).act _ (L.sensorMul A B) ?_
    exact ((d.raw E).tendsto_stage.eventually (R.sensor_mul A B)).mono
      fun j h => ⟨_,h,rfl⟩
  wire := by
    intro A B x a b g hx hw
    refine hx.act _ (L.sensorMap g) ?_
    have h : ∀ᶠ j in (d.raw E).V.f, ∃ g', Stack.Shows j.2 g g' ∧
        (d.bulb e j).wire g' (a (d.bulb e j)) = b (d.bulb e j) := hw
    filter_upwards [h] with j hj
    obtain ⟨_,hk,eq⟩ := hj
    exact ⟨_, R.sensor_map g hk, eq⟩
  afford ha := by
    obtain ⟨_,h⟩ := D.eligible _ (hr.eligible ha (.of_forall fun _ => rfl))
    exact d.mic_all e H h

lemma taken {s} {a : Gleam p s} (ha : (d.raw E).Eligible (d.draft p a)) {y}
    (hy : ∀ e, (d.usher e H hr hT).Sees a (y e)) :
    D.d.Rel (D.take s (d.draft p a)) y := by
  obtain ⟨u,h,rel⟩ := H.link_iff.mp (D.link_take _ ha)
  have : u = y := funext fun e => (d.usher e H hr hT).unique (hy e) (h e) |>.symm
  subst y
  exact rel

end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
