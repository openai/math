module
public import OAI.NumberTheory.EllipticRank.Bisq.Pile
public import OAI.NumberTheory.EllipticRank.Bisq.Rect
public import OAI.NumberTheory.EllipticRank.Bisq.Reads

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}

namespace Pile

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (x y : Pile z)

private theorem cuts_leak (t u) :
    (x.paved.toRaw.cut t).leak (y.paved.toRaw.cut u) =
    ravg fun i => ((x.grain i).toRaw.cut t).leak ((y.grain i).toRaw.cut u) := by
  simp only [Dust.cut,cut,leak]

theorem pair_raw :
    x.paved.toRaw.pair y.paved.toRaw =
      ravg (fun i => (x.grain i).toRaw.pair (y.grain i).toRaw) :=
  (Flag.Rect.through x.paved.on y.paved.on
    (fun i => (x.grain i).on) (fun i => (y.grain i).on)
    (by legal) (by legal) (x.cuts_leak y)).1

theorem tail_raw (r) :
    x.paved.toRaw.tail y.paved.toRaw r ^ 2 =
      ravg (fun i => (x.grain i).toRaw.tail (y.grain i).toRaw r ^ 2) :=
  (Flag.Rect.through x.paved.on y.paved.on
    (fun i => (x.grain i).on) (fun i => (y.grain i).on)
    (by legal) (by legal) (x.cuts_leak y)).2 r

theorem pair :
    x.plant.pair y.plant =
      ravg (fun i => (x.grain i).valPt.pair (y.grain i).valPt) :=
  (x.paved.projects.pair y.paved.projects).eq
    (Arena.Obj.reads_ravg (fun i => (x.grain i).projects.pair (y.grain i).projects))
    (x.pair_raw y)

open Arena.Pt

theorem tail (t) :
    x.plant.tail y.plant t ^ 2 =
      ravg (fun i => (x.grain i).valPt.tail (y.grain i).valPt t ^ 2) :=
  have e : topS.Tiny ((z.main.G.res t.val).val - t.val) := by rtrop
  (x.paved.projects.tail2 y.paved.projects e).eq
    (Arena.Obj.reads_ravg (fun i => (x.grain i).projects.tail2 (y.grain i).projects e))
    (x.tail_raw y _)

theorem d :
    x.plant.d y.plant ^ 2 =
      ravg (fun i => (x.grain i).valPt.d (y.grain i).valPt ^ 2) := by
  rw [d_sq_pair,pair,pair,pair]
  focus_sum; intro; rw [d_sq_pair]

variable (w : Pile z)

theorem segment {t : topS.R} (l : 0 ≤ t) (u : t ≤ 1)
    (h : ∀ i, (w.grain i).valPt = (x.grain i).valPt.seg (y.grain i).valPt t) :
    w.plant = x.plant.seg y.plant t := by
  symm
  rw [← d_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  apply le_trans (d_seg_sq _ _ _ l u)
  rw [d,d,d]
  focus_sum
  intro i
  rw [h]
  rw [d_comm, d_seg_start _ _ l u, d_comm (y.grain i).valPt, d_seg_end _ _ l u]
  apply le_of_eq; ring

theorem plus
    (h : ∀ i, (w.grain i).valPt = (x.grain i).valPt + (y.grain i).valPt) :
    w.plant = x.plant + y.plant := by
  symm
  rw [← d_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [d_sq,norm_add_sq,← pair_self,← pair_self,← pair_self]
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (x.plant.pair_superadd y.plant w.plant) (by rtrop : (0 : topS.R) ≤ 2)) _)
  simp only [pair]
  focus_sum
  intro i
  rw [h]
  flat (x.grain i).valPt (y.grain i).valPt
  cash
