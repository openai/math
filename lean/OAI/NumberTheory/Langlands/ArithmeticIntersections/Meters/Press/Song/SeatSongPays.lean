module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.SeatSong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat.SeatCast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.SeatNode
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stencil.Valid.PrintsTame

/-!
# Register any printed request with tap credit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements _root_.Filter Node Node.Raw BLine Reel Jensen
open scoped Ac PF.PrimeCentral _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]
variable {E : Finset Nat.Primes} {p : E} {d : Press B} {T : PlaceTower} {a : Archive B}
variable {S : StudyOf p} {V : Region p}

namespace Press

namespace Song

open Geometry.Langlands

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] {R : Printer (d.raw E) L}
variable {D : Node.Console R p} (H : D.Playback)
variable (e : (d.raw E).Sample p)

open Selection

variable {U : UFrame ℕ}
variable {K : LabelKit} {o : Loom K} {c : Crown U o.proto} {σ : Script K}
variable (f : Tailor o c σ) (t : PosReal)
variable {A : Lab K}

abbrev tap (j : Node.Tick) (x : σ.samples.Draw p A) :=
  x.eval (X := fun A => (seed e j).src ((d.raw E).sensor (Rack.slot (U := U) o c t A) j.2))
    (fun i => f.sample i t (d.bulb e j))

def Credit (x : Ground p → σ.samples.Draw p A) : Prop :=
  ∀ e', Funded (d.raw E).V.f _ V (q.gens e') (fun j z => tap e' f t j (x z))

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

abbrev seat (h : d.U = U) := (d.usher e H q.hr q.host.levels).reseat h

abbrev digitAt (h : d.U = U) (x : σ.samples.Draw p A) :=
  x.eval (X := fun A => D.site e (L.sensorRow (Rack.slot (U := U) o c t A)))
    ((q.seat H e h).performance f t).sample

variable {f} {sched : Story.Schedule}
variable (hf : f.Ready T E sched) (h : d.U = U)

include hf

lemma melt (x : σ.samples.Draw p A) :
    Snow 0 (q.digitAt H e f t h x) ∧
    H.receiver.Hears e (R.sensor (Rack.slot (U := U) o c t A))
      (fun j => tap e f t j x) (q.digitAt H e f t h x) := by
  cases x with
  | mk i =>
    let r := q.seat H e h
    exact ⟨r.snow_sample p.2 hf t i, r.plays_sample p.2 hf t i⟩

lemma register [TestAPI] {F : Stencil σ.samples} (hv : F.Valid σ)
    {x : Ground p → σ.samples.Draw p A} (hx : x ∈ F p S V A)
    (hc : q.Credit f t x) :
    q.Registers H (fun e z => q.digitAt H e f t h (x z)) := by
  have hp e : Prints σ x (fun z => q.digitAt H e f t h (x z)) t := by
    have g := (q.seat H e h).daylight p.2 hf t
    exact Play.GoodAt.prints g.good t.prop.le g.rail.zero x
  obtain ⟨b,hb⟩ := hv.bound_prints q.hv.isOpen q.hv.sub hx t
  refine ⟨?_, b, fun e => hb (hp e) le_rfl⟩
  intro e
  have n z := q.melt H e t hf h (x z)
  refine ⟨hv.tame_prints q.hv.isOpen q.hv.sub hx (hp e) ?_, ?_, ?_⟩
  · intro z _
    rw [dist_comm]
    exact (n z).1
  · intro z
    have m := integral_displacement 0 (q.digitAt H e f t h (x z))
    rw [(n z).1] at m
    simpa using m.symm
  · exact ⟨_, ⟨(),R.sensor (Rack.slot (U := U) o c t A)⟩, _, hc e, fun z _ => (n z).2⟩

end Song
end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
