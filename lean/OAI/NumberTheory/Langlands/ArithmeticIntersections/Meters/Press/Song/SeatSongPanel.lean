module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Song.SeatSongPays
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FilmPanel

/-!
# Tick panel reading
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

variable (q : d.Song T a p S V)
variable {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] {R : Printer (d.raw E) L}
variable {D : Node.Console R p} (H : D.Playback)
variable (e : (d.raw E).Sample p)

include q

lemma tends_n : Tendsto (fun j => (seed e j).n) (d.raw E).V.f d.U.f :=
  (Lantern.sky_n ..).comp (d.lights e q.hr)

lemma tends_m : Tendsto (fun j => ((seed e j).m : ℝ)) (d.raw E).V.f atTop :=
  (Lantern.sky_M ..).comp (d.lights e q.hr)

open Digit
variable [PacketAPI] [PeriodAPI] [Digit.RowAPI]

lemma byReading (j : d.Step p) (P : Panel j.n.factorial)
    (F : ALab finiteKit) [PPower p F] (U : Ground p → DShell p F)
    (x : Ground p → j.src ((d.L j.n).sensorRow (P.label F.lab)))
    (hx : ∀ z, pt z ∈ V → Stony (Digit.delta (P.factor * j.m) (U z)) →
      x z = (d.lamp j).w.display P (d.lamp j).k j.m F (U z)) :
    ByReading j.src S V (q.cue j).gens F U (P.factor * j.m) P.gain x := by
  have r := q.hr.shines j.m j.n j.ω
  refine ⟨r.conv, (q.cue j).joint, _, .refl _, r.scans.display_valid P, (q.cue j).renders _ _ _, ?_⟩
  intro z hz h
  erw [j.src.act_refl]
  exact hx z hz (stony_iff.mpr h)

end Song
end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
