module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SeatSongPays
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SongGuests

/-!
# Literal sample performance points for digit requests represent the node inputs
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

open Selection
variable {U : UFrame ℕ}
variable {K : LabelKit} {o : Loom K} {c : Crown U o.proto} {σ : Script K}
variable {f : Tailor o c σ}
variable {sched : Story.Schedule}

lemma represents (hf : f.Ready T E sched) (h : d.U = U) (t : PosReal)
    (i : σ.samples.Name p) :
    D.d.Rel (D.take _ (d.draft p (f.sample i t)))
      (fun e => ((q.seat H e h).performance f t).sample i) := by
  subst U
  apply d.taken H q.hr q.host.levels
  · exact q.hr.eligible (hf.afford p.2 i t) (.of_forall fun _ => rfl)
  · exact fun e => (q.seat H e rfl).plays_sample p.2 hf t i

end Press.Song
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
