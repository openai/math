module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SeatSongPanel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat.SeatOrd
public import OAI.NumberTheory.Langlands.StrongStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lights

/-!
# Ordinary inputs on literal samples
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

open ArithmeticGeometry.Langlands

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] {R : Printer (d.raw E) L}
variable {D : Node.Console R p} (H : D.Playback)
variable (e : (d.raw E).Sample p)
variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

open Digit BX
variable {stockN : Counts} [StackBook stockN]
variable (s : Story.Schedule)

open Ordinary
variable [PacketAPI] [PeriodAPI] [Digit.RowAPI] [LightsAPI] [ReadingGlow] [BoxBranchAPI]

variable (lamps : Lights S V) {o : OrdFrame} (h : d.U = o.U) (t : PosReal)
variable (F : o.replica) [∀ i, PPower p (F.seq i)] {X : Ground p → OShell p (fun i => F.seq i)}

include lamps

theorem ordinary [MeterMotion.{0}] (hx : WideMovesOn o.digitScale S V X) :
    q.Registers H (A := L.sensorRow (Rack.slot (U := o.U) o.loom (crown o) t F.obj.lab))
      (fun e z => digit ((q.seat H e h).window E s t) F (X z)) := by
  have quiet := LightsAPI.quiet lamps q.hv.isOpen q.hv.sub (o.finiteRate F) hx
  refine q.register H t (Ordinary.ready (o := o) (E := E) (sch := s)) h
    (strong_valid o _ _) (MotionPlus.mk F X hx quiet) ?_
  intro e'
  let P (j) := Ordinary.panel o t (seed e' j).n
  have hn := q.tends_n e'
  rw [h] at hn
  refine MeterMotion.funded_ordinary q.hv.isOpen q.hv.sub F.seq hx (o.finiteRate F) hn
    (t := fun j => (P j).factor * (seed e' j).m)
    (w := fun j => (P j).gain) (w' := t.val) ?_ ?_ ?_
  · refine (q.tends_m e').congr' (.of_forall fun j => ?_)
    let n := (seed e' j).n
    change _ = fac n * _ / fac n
    rw [mul_div_cancel_left₀ _ (fp n).ne']
  · refine ((gain_limit (o := o) t).comp hn).congr' (.of_forall fun j => ?_)
    let n := (seed e' j).n
    change (P j).gain * fac n ^2 * (fac n * o.M n) =
      (P j).gain * (fac n ^3 * (o.M n : ℝ))
    ring
  · refine .of_forall fun j => ?_
    let n := (seed e' j).n
    apply q.byReading (seed e' j) (P j) (F.seq n) (fun z => X z n)
    intro z hz hs
    exact display t (d.lamp _) (hx.valid hz) hs

theorem still_ord (hx : BranchMovesOn o.digitScale S V X) (z) (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, ∀ e,
      let c := (q.seat H e h).window E s t
      digit c F (X y) = digit c F (X z) := by
  have hy : ∀ᶠ y in 𝓝 z, pt y ∈ V := continuous_pt.continuousAt (q.hv.isOpen.mem_nhds hz)
  have k := LightsAPI.still lamps q.hv.isOpen q.hv.sub (o.finiteRate F) hx
  have valid {z} := WideMovesOn.valid (.inr hx) (z := z)
  filter_upwards [hy, k z hz] with y hy le
  intro e c
  have a := voice ((q.seat H e h).north p.2 s t) F
  suffices dist (digit c F (X y)) (digit c F (X z)) ^ 2 = 0 by simpa
  exact le_antisymm ((a.iso (valid hy) (valid hz)).le.trans
    (mul_nonpos_of_nonneg_of_nonpos t.prop.le le)) (sq_nonneg _)

end Song
end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
