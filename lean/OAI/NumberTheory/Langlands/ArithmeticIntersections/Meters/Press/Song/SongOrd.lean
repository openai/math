module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SongSeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SeatSongOrd

/-!
# Across node samples, ordinary digit moves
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

namespace Press.Song

open ArithmeticGeometry.Langlands

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]
variable {R : Printer (d.raw E) L} {D : Node.Console R p} (H : D.Playback)
variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

open Digit BX
variable {stockN : Counts} [StackBook stockN]
variable (s : Story.Schedule)
variable [MeterMotion.{0}]

open Ordinary
variable [PacketAPI] [PeriodAPI] [Digit.RowAPI] [LightsAPI] [ReadingGlow] [BoxBranchAPI]
variable (lamps : Lights S V) {o : OrdFrame} (h : d.U = o.U) (t : PosReal)
variable (F : o.replica) [∀ i, PPower p (F.seq i)] {X : Ground p → OShell p (fun i => F.seq i)}
include lamps

theorem sings_ord (hx : BranchMovesOn o.digitScale S V X) :
    q.Sings H (A := L.sensorRow (Rack.slot (U := o.U) o.loom (crown o) t F.obj.lab))
      (fun z => D.take _ (d.draft p ((album o T s E).tailor.sample ⟨F,X z⟩ t)))
      (fun e z => digit ((q.seat H e h).window E s t) F (X z)) :=
  q.sings_of_still H (q.ordinary H s lamps h t F (.inr hx)) (q.still_ord H s lamps h t F hx)
    (fun z => q.represents H (Ordinary.ready (o := o) (sch := s)) h t ⟨F,X z⟩)

end Press.Song
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
