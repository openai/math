module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SongGuests
import OAI.NumberTheory.Langlands.Jensen.Integrate
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Synchronized tests in aggregate
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Filter Node Node.Raw BLine Reel Jensen
open scoped Ac PF.PrimeCentral

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]
variable {E : Finset Nat.Primes} {p : E} {d : Press B} {T : PlaceTower} {a : Archive B}
variable {S : StudyOf p} {V : Region p}

namespace Press.Song

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]

variable {R : Printer (d.raw E) L} {D : Node.Console R p} (H : D.Playback)

theorem aggregate_joint [DebtTransfer.{0,0,0,0,0,0}] (conv : LMS.ConvolutionAPI.{0}) :
    On D.T V (fun _ => {x | ∃ f, q.Sings H x f}) := by
  have on := fun i => q.chorus_joint H i conv
  apply On.of_disintegrated q.hv.isOpen D.d on
  rintro A x ⟨f,hf⟩
  refine ⟨f, .of_bounds ?_ hf.equi, fun e => (on e).markOn (hf.mem e), hf.agrees⟩
  obtain ⟨b,hb⟩ := hf.bound
  intro z hz
  use b
  filter_upwards [tendsto_pt_cn z (q.hv.isOpen.mem_nhds hz)] with y hy
  exact fun _ => hb _ _ hy

end Press.Song
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
