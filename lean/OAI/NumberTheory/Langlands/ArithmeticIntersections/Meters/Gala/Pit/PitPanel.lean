module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.PitWear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FilmPanel

/-!
# Credit by raw panel display
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Reel Node _root_.Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {p : E} {S : StudyOf p} {V : Region p}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

namespace Gala

namespace Pit

variable (q : g.Pit s T a p S V) (e : (g.A.prime p).Eval)
open Digit

include q

lemma lamp : Tendsto g.d.lamp (g.t.read p e).filter (Lantern.sky g.d.U p) := by
  have := (q.hg.broadcasts.channel p.2 e).sky
  rwa [show g.dial.f e = _ from Venue.Tour.dial_f g.t] at this

lemma tends_n : Tendsto (fun j : g.d.Step p => j.n) (g.t.read p e).filter g.d.U.f :=
  (Lantern.sky_n ..).comp (q.lamp e)

lemma tends_m : Tendsto (fun j : g.d.Step p => (j.m : ℝ)) (g.t.read p e).filter atTop :=
  (Lantern.sky_M ..).comp (q.lamp e)

variable [PacketAPI] [PeriodAPI] [Digit.RowAPI]

lemma byReading (j : g.d.Step p) (P : Panel j.n.factorial)
    (D : ALab finiteKit) [PPower p D] (U : Ground p → DShell p D)
    (x : Ground p → j.src ((g.d.L j.n).sensorRow (P.label D.lab)))
    (hx : ∀ z, pt z ∈ V → Stony (Digit.delta (P.factor * j.m) (U z)) →
      x z = (g.d.lamp j).w.display P (g.d.lamp j).k j.m D (U z)) :
    ByReading j.src S V (q.gens j) D U (P.factor * j.m) P.gain x := by
  have r := q.ready.shines j.m j.n j.ω
  refine ⟨r.conv, (q.cue j).joint, _, .refl _, r.scans.display_valid P, (q.cue j).renders _ _ _, ?_⟩
  intro z hz h
  erw [j.src.act_refl]
  exact hx z hz (stony_iff.mpr h)

end Pit
end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

