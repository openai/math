module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Split
public import OAI.NumberTheory.Langlands.Port.Stamp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Ray

/-!
# Sliding cells via bounded stamp-preserving translations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)
variable {M s} {z w : Set Wire}

/-- Translation of a cell: bounded displacement similarity preserving the
test that a placement is installed. We will use translations when their
origins are supported away from the cell. -/
structure Slides (f : M.Cell s z → v.system M.hubRow) : Prop where
  similarity : BT.Similarity f 1
  bounded : ∃ d, ∀ x, dist (f x) x.pt ≤ d
  stamp {a : Word} (e : a.Placement) (he : e.range ⊆ z)
      (t : v.system (M.wordRow a)) (x y : M.Cell s z) :
    Port.Stamp (M.land e) t x.pt y.pt → Port.Stamp (M.land e) t (f x) (f y)

namespace Slides

variable {f g : M.Cell s z → v.system M.hubRow}

theorem comp {i : M.Cell s z → M.Cell s w} {j : M.Cell s w → v.system M.hubRow}
    (hj : Slides j) (hi : Slides (fun x => (i x).pt)) (h : z ⊆ w) :
    Slides (fun x => j (i x)) where
  similarity := hj.similarity.comp_one (Cell.similarity_pt.cancel_one hi.similarity)
  bounded := by
    obtain ⟨d,hd⟩ := hj.bounded
    obtain ⟨e,he⟩ := hi.bounded
    exact ⟨d+e, fun x =>
      (dist_triangle _ (i x).pt _).trans (add_le_add (hd _) (he _))⟩
  stamp e he t x y k := hj.stamp e (he.trans h) t _ _ (hi.stamp e he t x y k)

theorem installed (hf : Slides f) {a : Word} (e : a.Placement) (he : e.range ⊆ z)
    (t : v.system (M.wordRow a)) :
    Port.Stamp (M.land e) t (f 0) (f (Cell.placed M s e he t)) :=
  hf.stamp e he t _ _ (Port.Stamp.zero (B := M.hubRow) _ _)

variable [s.Good]

/-- Determined by the origin. -/
theorem unique (hf : Slides f) (hg : Slides g) (h : f 0 = g 0) (x) : f x = g x := by
  refine Cell.ext_on hf.similarity hg.similarity h ?_ ?_ x
  · intro p hp t
    obtain ⟨_,bf⟩ := hf.bounded
    obtain ⟨_,bg⟩ := hg.bounded
    apply tendsto_nhds_unique (Cell.tendsto_parallel (hf.similarity.isometry rfl) bf hp t)
    rw [h]
    exact Cell.tendsto_parallel (hg.similarity.isometry rfl) bg hp t
  · intro a e he t
    apply (hf.installed e he t).unique
    rw [h]
    exact hg.installed e he t

theorem sun_reach (hf : Slides f) {p : M.space.pred Mat.one} (hp : Lives z p) (t)
    (h : M.Reach s w (f 0)) (h' : Lives w p) :
    M.Reach s w (f (Cell.sun M s hp t)) := by
  obtain ⟨_,b⟩ := hf.bounded
  exact (Reach.isClosed M s w).mem_of_tendsto
    (Cell.tendsto_parallel (hf.similarity.isometry rfl) b hp t)
    (.of_forall fun _ => Reach.interp h (.sun h' _) _)

end Slides

namespace Split
variable (j : M.Split z)

def fuse (x y : v.system M.hubRow) :=
  j.combine v (j.getL v x) (j.getR v y)

@[simp] theorem fuse_send (u w) :
    j.fuse (j.sendL v u) (j.sendR v w) = j.combine v u w := by simp [fuse]

theorem fuse_swap (x y : v.system M.hubRow) :
    j.swapZone.fuse y x = j.fuse x y := by
  have e : j.swapZone.getR v x = j.getL v x := by
    unfold getR getL sendR sendL
    rw [j.inr_swapZone]
    rfl
  unfold fuse
  rw [e]
  exact j.combine_swap v _ _

variable [s.Good]

theorem fuse_zero_right {x} (hx : M.Reach s z x) : j.fuse x 0 = x := by
  have e : j.sendR v 0 = 0 := Port.sys_zero ..
  rw [← j.sendL_getL hx, ← e, fuse_send, combine_zero_right]

theorem fuse_zero_left {y} (hy : M.Reach s zᶜ y) : j.fuse 0 y = y :=
  (j.fuse_swap ..).symm.trans (j.swapZone.fuse_zero_right hy)

theorem slides_left (hw : w ⊆ z) (y) : Slides (fun x : M.Cell s w => j.fuse x.pt y) where
  similarity := (j.similarity_combine_left ..).comp_one (j.sim_getL hw)
  bounded := by
    refine ⟨dist (j.getR v y) 0, fun x => ?_⟩
    have e := ((j.similarity_combine_right v (j.getL v x.pt)).isometry rfl).dist_eq
      (j.getR v y) 0
    rw [combine_zero_right, j.sendL_getL (x.reached.mono hw)] at e
    exact e.le
  stamp {a} e he t x x' h := by
    obtain ⟨q,k⟩ := j.sideL.land e (he.trans hw)
    have aux : Port.Stamp q t (j.getL v x.pt) (j.getL v x'.pt) := by
      apply (Port.Stamp.port (C := M.hubRow) _ _ _ _ j.inl).mp
      change Port.Stamp _ _ (j.sendL ..) (j.sendL ..)
      rw [j.sendL_getL (x.reached.mono hw), j.sendL_getL (x'.reached.mono hw)]
      exact k ▸ h
    exact k ▸ (Port.Stamp.frame _ _ _ _ (j.getR v y) j.rowIso).mpr aux

theorem slides_right (hw : w ⊆ zᶜ) (x) : Slides (fun y : M.Cell s w => j.fuse x y.pt) := by
  simp only [← j.fuse_swap]
  exact j.swapZone.slides_left hw x

end Split

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
