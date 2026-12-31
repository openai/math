module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Aisle.Stamp
public import OAI.NumberTheory.Langlands.Negative
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Localizing literal data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Aisle

open Reel Arith Arith.Place
open scoped Ac

variable {R : Arith} [Grouping R] {u v : R.Place} [v.Central]
  {p : ℕ} [Fact p.Prime]

/-- The literal archive at a refinement, by restricting its bounded arrows. -/
def restrict (d : ReelCase p u) (h : v.SectorOf u) : ReelCase p v where
  shelf := letI := d.central; d.shelf.after h.resLFun

variable {d : ReelCase p u} {S : StudyOf p} {U : Region p} {r : Request p}

theorem restrict_valid (h : v.SectorOf u) (hd : d.Valid) : (restrict d h).Valid := by
  let := d.central
  exact { law := {
            law := fun a => (hd.law.law a).after h.resLFun
            rank_eq := hd.law.rank_eq
            cost_bound := fun a _ _ _ _ s b => h.hasBound_resL (hd.law.cost_bound a s b)
          }
          neutral := hd.neutral }

variable [R.Complete] [PaintAPI] [LMS.RevalueAPI.{0}]

omit [LMS.RevalueAPI.{0}] in
private theorem blue (h : v.SectorOf u) (hd : d.Valid) (hr : r.Good S U)
    (y : r.f.Space) (hy : y ∈ r.f.blue) :
    u.resLat v (d.paint r y) = (restrict d h).paint r y := by
  let := d.central
  have k := hr.info.toClean
  rw [(hd.paintFacts hr).paint_eq hy, ((restrict_valid h hd).paintFacts hr).paint_eq hy]
  exact restrict_stamp h (r.fee_nonneg k)
    (hd.law.cost_bound r.a (Request.good_frame k hy).small (Request.bound_frame k hy).hom)

/-- The localized literal generator at evaluation agrees on U with the grouped one
under any evaluation identification respecting lattice restriction. -/
theorem trace (h : v.SectorOf u) (hd : d.Valid) (hr : r.Good S U)
    (pos : 0 < (d.base r).rank)
    (e : v.Eval) (j : (e.expand u).system.Embedding e.system)
    (hj : ∀ {A : Row R.B} (x : u.Lat A.bdl), j ((e.expand u).pt x) = e.pt (u.resLat v x))
    {z : Ground p} (hz : BLine.pt z ∈ U) :
    j (d.trace r pos (e.expand u) z) = (restrict d h).trace r pos e z := by
  let x (y : r.f.Space) := d.pt r pos (e.expand u) (d.paint r y)
  let w (y : r.f.Space) : e.system (d.row r pos) :=
    (restrict d h).pt r pos e ((restrict d h).paint r y)
  let o := r.f.obs z
  have ho := hr.info.valid hz
  change j (x o) = w o
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨δ, hδ, H⟩ := hr.uniform _ (half_pos hε)
  obtain ⟨y, hy, k⟩ := hr.info.dense ho δ hδ
  have hy' := hr.info.subset hy
  have eqn : j (x y) = w y :=
    (hj _).trans (congrArg e.pt (blue h hd hr y hy))
  refine (dist_triangle _ (j (x y)) _).trans ?_
  rw [(j.isometry _).dist_eq, dist_comm (x o), eqn]
  rw [zero_add]
  refine le_trans (b := ε/2 + ε/2) (add_le_add ?_ ?_) (add_halves ε).le
  · exact ((H hd).paint hy' ho k |>.eval pos (e.expand u))
  · exact ((H (restrict_valid h hd)).paint hy' ho k |>.eval pos e)

/-- Localized literal generators are covered, up to equality on their region. -/
theorem generator (h : v.SectorOf u) (hd : d.Valid)
    (e : v.Eval) (j : (e.expand u).system.Embedding e.system)
    (hj : ∀ {A : Row R.B} (x : u.Lat A.bdl), j ((e.expand u).pt x) = e.pt (u.resLat v x))
    {A : Row R.B} {x} (hx : x ∈ (restrict d h).generators e S U A) :
    ∃ y ∈ d.generators (e.expand u) S U A,
      ∀ z : Ground p, BLine.pt z ∈ U → j (y z) = x z := by
  obtain ⟨_, H, rfl⟩ := hx
  cases H with
  | @of_request r hr pos =>
    exact ⟨d.trace r pos (e.expand u), ⟨_, .of_request (d := d) hr pos, rfl⟩,
      fun _ => trace h hd hr pos e j hj⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Aisle
