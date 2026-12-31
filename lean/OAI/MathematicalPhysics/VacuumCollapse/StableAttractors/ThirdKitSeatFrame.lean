module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterLabel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries

-- internal

/-!
# Algebra of seat coframes and labels

In a seat with positive coframe A, a Minkowski label determines a carrier
covector, frame and projection map in stationary coordinates, all related
by the same isometry. In particular the last row of projection is the
covector itself; the spatial part of that covector gives ray data; ray
velocity is the first column of the frame. We also handle spatial rotations.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Entries
open Mat

namespace Coframe

variable {g A B : Mat 4}

-- begin internal

private lemma mink_time (v : X 4) : (mink 3).bil v dtCov = -v 0 := by
  entries (defs := [mink, dtCov])

-- end internal

/-- To check the time orientation, one witness suffices. -/
theorem of_witness (hg : Temporal g) (hp : (mink 3).pull A = g)
    (hd : 0 < A.det) {u : X 4} (hu : Future g dtCov u) (ht : 0 < A.mv u 0) :
    Coframe g A := /-impl-/ by
  refine ⟨hg, hp, ?_, hd⟩
  have he : A.mv (A.inv.col 0) = dtCov := by
    have e : A.inv.col 0 = A.inv.mv dtCov := by entries (defs := [dtCov, Mat.col])
    rw [e, mv_inv_mv hd.ne']
  have neg : g.bil u (A.inv.col 0) < 0 := by
    rw [← hp, pull_bil, he, mink_time]
    exact neg_neg_of_pos ht
  exact hg.coord_pos (v := A.inv.col 0)
    (hg.future_of_neg hu (by rw [← hp, pull_bil, he, mink_time]; simp [dtCov]) neg)
    (fun e => neg.ne (by rw [e, bil_zero_right]))

-- begin internal

private lemma viaFuture (hg : Temporal g) (hp : (mink 3).pull A = g)
    (hd : 0 < A.det)
    (hf : ∀ v, Future (mink 3) dtCov (A.mv v) ↔ Future g dtCov v) :
    Coframe g A := by
  apply of_witness hg hp hd (u := A.inv.mv dtCov)
  · rw [← hf, mv_inv_mv hd.ne']
    exact ⟨by rw [mink_time]; simp [dtCov], by simp [dtCov]⟩
  · rw [mv_inv_mv hd.ne']; simp [dtCov]

-- end internal

theorem canonical (hg : Temporal g) : Coframe g g.coframe := /-impl-/
  viaFuture hg hg.pull_coframe hg.det_coframe_pos hg.coframe_future

theorem spatial {R : Mat 3} (hR : R.IsRot) :
    Coframe (mink 3) (prepend 1 0 R).tp := /-impl-/ by
  have hp : (mink 3).pull (prepend 1 0 R).tp = mink 3 := by
    entries (defs := [mink, prepend]) [hR.1]
  refine viaFuture (temporal_mink _) hp ?_ ?_
  · rw [det_tp, prepend_det, hR.2, one_mul]
    exact zero_lt_one
  · intro x
    have he : (prepend 1 0 R).tp.mv x 0 = x 0 := by entries (defs := [prepend])
    rw [Future, Future, ← pull_bil, hp, dtCov_dot, dtCov_dot, he]

variable (h : Coframe g A)
include h

theorem det_ne : A.det ≠ 0 := /-impl-/
  h.det_pos.ne'

theorem ortho : OrthoFrame g A.inv := /-impl-/ by
  rw [OrthoFrame, ← h.pull, pull_inv_cancel _ h.det_ne]

theorem dual : g.inv.pull A.tp = mink 3 := /-impl-/ by
  have he : g.pull A.inv = mink 3 := h.ortho
  have ht := congrArg Mat.inv he
  rwa [inv_pull, inv_inv h.det_ne, mink_inv] at ht

theorem future (v : X 4) : Future (mink 3) dtCov (A.mv v) ↔ Future g dtCov v := /-impl-/ by
  have hf : Future g dtCov (A.inv.col 0) :=
    ⟨(h.ortho.bil_col _ _).trans_le (show (-1:ℝ) ≤ 0 by norm_num),
      by rw [dtCov_dot]; exact h.orient.le⟩
  rw [← h.ortho.future_mv h.temporal hf, inv_mv_mv h.det_ne]

theorem lightlike (v : X 4) : Lightlike (mink 3) dtCov (A.mv v) ↔ Lightlike g dtCov v := /-impl-/ by
  have he : (mink 3).bil (A.mv v) (A.mv v) = g.bil v v := by rw [← pull_bil, h.pull]
  constructor
  · intro hv
    exact ⟨he.symm.trans hv.1, by
      rw [dtCov_dot]
      exact h.temporal.coord_pos ((h.future v).mp hv.future)
        (fun e => hv.ne (by rw [e, mv_zero]))⟩
  · intro hv
    exact ⟨he.trans hv.1, by
      rw [dtCov_dot]
      apply (temporal_mink 3).coord_pos ((h.future v).mpr hv.future)
      exact fun e => hv.ne (by rw [← inv_mv_mv h.det_ne v, e, mv_zero])⟩

theorem rotate (hB : Coframe (mink 3) B) : Coframe g (B.mm A) := /-impl-/ by
  apply viaFuture h.temporal
  · rw [pull_mm, hB.pull, h.pull]
  · rw [det_mm]; exact mul_pos hB.det_pos h.det_pos
  · intro v; rw [mm_mv, hB.future, h.future]

theorem relative (hB : Coframe g B) : Coframe (mink 3) (A.mm B.inv) := /-impl-/ by
  apply viaFuture (temporal_mink _)
  · rw [pull_mm, h.pull]; exact hB.ortho
  · rw [det_mm, det_inv]; exact mul_pos h.det_pos (inv_pos.mpr hB.det_pos)
  · intro v; rw [mm_mv, h.future, ← hB.future, mv_inv_mv hB.det_ne]

end Coframe

namespace Label.Ok

variable {L : Label} (h : L.Ok)
include h

theorem nullFrame : NullFrame (mink 3) L.frame := /-impl-/ by
  unfold NullFrame
  entries (defs := [Label.rows, Label.frame, mink, nullMink]) [h.freq_ne, h.2.1]

theorem det_frame : L.frame.det = 1 := /-impl-/ by
  entries (defs := [Label.rows, Label.frame]) [h.freq_ne, h.2.2]

theorem proj_eq (i : Fin 3) : L.proj i = L.frame.inv i.succ := /-impl-/ by
  rw [h.nullFrame.inv_eq]
  revert i
  entries (defs := [Label.frame, Label.proj, Label.cov, mink, nullMink])

end Label.Ok

namespace Kit

theorem ghost_ok : ghost.Ok := /-impl-/ by
  refine ⟨zero_lt_one, ?_, ?_⟩ <;> simp only [ghost, Label.rows] <;> entries

namespace Seat

variable {g : Mat 4} (s : Seat) (L : Label)

theorem proj_last : s.proj L 2 = s.cov L := /-impl-/ by
  entries (defs := [proj, cov]) (rw := [L.proj_last])

theorem first : (s.frame L).tp 0 = s.A.inv.mv L.ray := /-impl-/ by
  entries (defs := [frame, Label.frame, Label.ray])

variable {L} (h : Coframe g s.A) (hl : L.Ok)
include h hl

theorem nullFrame : NullFrame g (s.frame L) := /-impl-/ by
  rw [NullFrame, frame, pull_mm, show g.pull s.A.inv = _ from h.ortho]
  exact hl.nullFrame

-- begin internal

private lemma light : Lightlike g dtCov ((s.frame L).tp 0) := by
  rw [← h.lightlike, s.first, mv_inv_mv h.det_ne]
  exact ⟨hl.null_ray, by rw [dtCov_dot, L.ray_zero]; exact hl.freq_pos⟩

-- end internal

theorem frame_time : 0 < s.frame L 0 0 := /-impl-/ by
  simpa only [dtCov_dot] using! (s.light h hl).2

theorem frame_det : 0 < (s.frame L).det := /-impl-/ by
  rw [frame, det_mm, hl.det_frame, mul_one, det_inv]; exact inv_pos.mpr h.det_pos

set_option linter.unusedSectionVars false in -- uniform API (doesn't require hl)
theorem frame_cov : g.mv ((s.frame L).tp 0) = s.cov L := /-impl-/ by
  rw [s.first, ← h.pull, pull, mm_mv, mm_mv, mv_inv_mv h.det_ne, L.mv_ray]; rfl

theorem proj_eq (i : Fin 3) : s.proj L i = (s.frame L).inv i.succ := /-impl-/ by
  rw [frame, inv_mm, inv_inv h.det_ne, proj]
  unfold Mat.mm
  rw [hl.proj_eq]

theorem vel : Ray.vel g 0 (s.center L).2 = (s.frame L).tp 0 := /-impl-/ by
  change Ray.vel _ _ (X.tail (s.cov L)) = _
  rw [← s.frame_cov h hl]
  exact Ray.vel_tail h.temporal (by rw [neg_zero]; exact (s.light h hl).1) (s.frame_time h hl).le

theorem cov_eq : s.cov L = Ray.cov g 0 (s.center L).2 := /-impl-/ by
  rw [← Ray.mv_vel h.temporal, s.vel h hl, s.frame_cov h hl]

theorem freq_pos : 0 < Ray.freq (s.center L) := /-impl-/ by
  have hj := s.frame_time h hl
  change 0 < (s.frame L).tp 0 0 at hj
  rw [← s.vel h hl, Ray.vel_zero h.temporal, div_pos_iff_of_pos_right h.temporal.lapse_pos] at hj
  exact Ray.freq_pos.mpr ((Ray.radicand_zero_pos h.temporal).mp (Ray.energy_pos.mp hj))

end Seat

end Kit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
