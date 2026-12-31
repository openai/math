module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SongSeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SeatSongPhys

/-!
# Across node samples, physical digit moves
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

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]
variable {R : Printer (d.raw E) L} {D : Node.Console R p} (H : D.Playback)
variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

open Digit BX
variable {stockN : Counts} [StackBook stockN]
variable (s : Story.Schedule)
variable [MeterMotion.{0}]

open Physical
variable [PacketAPI] [CatalystAPI] [Pricing] [Digit.RowAPI]
variable {u : Basis} (h : d.U = u.U) (b : DialWeight u.single) (t w : PosReal)
variable (F : ALab finiteKit) [PPower p F] {X : Ground p → DShell p F}
include s

theorem sings_phys (hx : MovesOn S V X) :
    q.Sings H (A := L.sensorRow (Rack.slot (U := u.U)
      u.single.loom (crown b) t (u.atlas w F.lab)))
      (fun z => D.take _ (d.draft p ((album b T).tailor.sample (w,⟨F,X z⟩) t)))
      (fun e z => digit ((q.seat H e h).porch b t w) F (X z)) :=
  q.sings_of_still H (q.physical H s h b t w F hx) (q.still_phys H s h b t w F hx)
    (fun z => q.represents H (Physical.ready (d := b) (sch := s)) h t (w,⟨F,X z⟩))

end Press.Song
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
