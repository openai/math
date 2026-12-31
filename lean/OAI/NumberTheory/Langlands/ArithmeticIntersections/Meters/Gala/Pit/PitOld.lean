module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Pit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue.Reader.RingBack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.ReelCase.StrokeAcross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Along
public import OAI.NumberTheory.Langlands.Jensen.DebtBasic

public import OAI.NumberTheory.Langlands.JensenMarks
/-!
# The archive's seat
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Reel Node Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {p : E} {S : StudyOf p} {V : Region p}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

namespace Gala

namespace Pit

open Jensen

variable (q : g.Pit s T a p S V) (e : (g.A.prime p).Eval)

/-- The carried archive is hosted, via financing the old strokes. -/
lemma archive [PaintAPI] {a' : Archive g.A} (ok : a'.Valid)
    (across : Archive.Across (B.preserves_push g.v.m) a a') :
    q.Hosts e a'.marking := by
  rintro _ _ ⟨_,gen,rfl⟩
  cases gen with | @of_request r h pos =>
  refine ⟨(ok p).trace_tame h pos e q.hv.isOpen, (ok p).trace_harm h pos e q.hv.isOpen, ?_⟩
  have val := q.hg.host.valid p
  let ho := val.rank_pos h
  let A := ((a p).row r ho).asBs (val.neutral _ _).boundedSlopes
  let R := g.t.read p e
  obtain ⟨i, hi⟩ := (across p).stroke val (ok p) h
  obtain ⟨k, read⟩ := Venue.Reader.reads_old R A
  obtain ⟨l, change⟩ := R.act k i
  let y : Ground p → (B.prime p).Lat A.asB.bdl := (a p).stroke r
  let x (j : g.d.Step p) (z : Ground p) : j.src ((g.d.L j.n).inclR.row A) :=
    (g.d.raw E).spread p j.n j.ω (A := A) (y z).pt
  have mark : (a p).Mark S V A.asB y := .of_request h ho
  refine ⟨_, l, x, ?_, ?_⟩

  · apply Jensen.Funded.mark
    · exact .of_forall fun j => (q.cue j).joint.markOn ((q.cue j).old A mark)
    let ev (j : g.d.Step p) := (g.d.c.harp j.ω).pitch
    have d (j : g.d.Step p) z z' : dist (x j z) (x j z') =
        dist ((a p).trace r ho (ev j) z) ((a p).trace r ho (ev j) z') :=
      (q.ready.voice j.n j.ω).sample_dist (A := A) _ _
    constructor
    · exact fun _ hz => ⟨V, q.hv.isOpen.mem_nhds hz, |-r.fee - r.fee|,
        .of_forall fun j _ hu _ hv => by
          rw [d]
          refine (BTMetric.dist_le_of_mem_Icc (val.trace_bound h ho _ hv)
            (val.trace_bound h ho _ hu)).trans ?_
          rw [BTMetric.dist_shift_shift_self, LMS.mass, Real.sqrt_one, one_mul]⟩
    · intro z hz ε hε
      filter_upwards [buds_fronds (h.equicontinuous q.hv.isOpen hz ε hε)] with _ hw
      exact .of_forall fun j => hw.mono fun y hy => by rw [d]; exact (hy val).eval ho (ev j)
  · intro z hz
    have hc := change (read (y z))
    rw [Place.Eval.act_pt, hi z hz] at hc
    exact hc

end Pit
end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

