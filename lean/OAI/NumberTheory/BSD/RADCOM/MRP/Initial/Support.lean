module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Layout
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic

/-!
# Support of walls, faces, lanes in the initial plot
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {T : Tower} {C : Sheet} {W : World T C} {R : ℕ}

theorem atom_valid {k : Kinds} {s : Finset ℕ} {e} (h : e ∈ s) :
    k.Valid s true (atom e) :=
  Kinds.Valid.diagId.mono (Finset.singleton_subset_iff.mpr h)

namespace AxisPair

theorem x_mem (a : AxisPair) : a.x ∈ a.axes := by simp [axes]

theorem y_mem (a : AxisPair) : a.y ∈ a.axes := by simp [axes]

theorem wt (a : AxisPair) : a.wall.wt = a.wall.v.sq := one_smul ℝ _

namespace Good

variable {a : AxisPair} (h : a.Good W)
include h

theorem mono : W.k.Mono (W.k a.x) a.axes :=
  (Kinds.mono_singleton.mpr h.kind.symm).insert rfl

theorem v_ne : a.wall.v ≠ 0 := by
  intro e
  have := congrArg (fun z : QRow ℕ => z () a.x) e
  simp [wall, QMat.unitRow_apply, h.ne] at this

theorem v_ray : W.k.RayOn a.axes a.wall.v := by
  apply h.mono.rayOn (rw := true)
  exact ⟨(QMat.cols_unitRow a.x_mem).add (QMat.cols_unitRow a.y_mem),
    (QMat.entriesIn_unitRow _ _).add (QMat.entriesIn_unitRow _ _), h.v_ne⟩

theorem step : W.Step a.axes a.wall := ⟨h.v_ray, trivial, zero_le_one⟩

theorem singleton : W.IsFace a.axes {a.wall} := h.step.singleton one_pos h.v_ne

theorem wt_valid : W.Valid a.axes a.wall.wt := Kinds.valid_wt h.step

theorem face (p) : W.IsFace a.axes (a.face p) := by
  cases p
  · exact WallDom.isFace_empty _
  · exact h.singleton

theorem offset (m) : W.Valid a.axes (a.offset m) := by
  cases m
  · exact Kinds.Valid.zero
  · exact h.wt_valid.neg

theorem width (w m) : W.Valid a.axes (a.width w m) := by
  rw [width_eq]
  exact (h.offset m).add (Kinds.Valid.diagId.real_smul w)

theorem cell (w m p) : Cell.OK W (a.cell w m p) :=
  ⟨h.has, h.face p, h.width w m⟩

end Good
end AxisPair

namespace Layout.Ready

variable {L : Layout R} (h : L.Ready W)
include h

theorem cells (σ w m p) : Cell.Frame W (L.cells σ w m p) where
  ok i := (h.matched σ i).cell ..
  apart _i _j := L.matched_sep σ

theorem base (σ w) : Cell.Frame W (fun i => (L.matched σ i).base w) :=
  h.cells _ _ (fun _ => false) (fun _ => false)

theorem lane (σ m p) (A : C.Ob) : (L.lane σ m p A).Valid W L.axes := by
  have d := (h.cells σ 0 m p).sum Finset.univ
  rw [total_cells, zero_smul, add_zero] at d
  exact ⟨⟨d.face, d.valid⟩, h.has⟩

theorem step (σ i) : W.Step L.axes (L.matched σ i).wall :=
  (h.matched σ i).step.kmono (L.pair_sub ..)

end Layout.Ready
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
