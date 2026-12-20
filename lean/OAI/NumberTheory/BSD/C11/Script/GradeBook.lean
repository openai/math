module

public import OAI.NumberTheory.BSD.C11.Script.Grading
public import OAI.NumberTheory.BSD.C11.Script.Mean
public import OAI.NumberTheory.BSD.C11.Script.Warps
import OAI.NumberTheory.BSD.C11.Script.BookTensor
import OAI.NumberTheory.BSD.C09.Chart.Follows
import OAI.NumberTheory.BSD.C11.GradeColumn.QSheet

/-!
# Cell weights and means on words

Tensor compatibility of a script ensures the following
from flatness for a given letter filtration:
* flatness on all words and sheets,
* the cell means there are the block sums of the letter means
  (for cells of positive weight).

By induction from the tensor rule on two words using
covariance for degrees and uniqueness of the product grading data.
-/

public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {G : Stage} {X X' Y Y' : G.Obj}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {I J : Type} [PartialOrder I] [PartialOrder J]

namespace Mural.Matches

variable [Finite I] [Finite J] {m : Mural I X Y} {n : Mural J X' Y'}
  {e : I ≃o J} {f : X ≅ₒ X'} {g : Y ≅ₒ Y'}

theorem wt_map (h : m.Matches n e f g) (i : I) :
    n.net.wt (e i) = m.net.wt i := by
  rw [Net.wt, ← h.hi, ← h.lo, ← Iso.cut_eq_map, ← Iso.cut_eq_map, Iso.len_cut, Iso.len_cut]
  rfl

variable [G.Full]

theorem flat_follows (h : m.Matches n e f g)
    {D : ColumnChart X} {E : ColumnChart X'} (hf : D.Follows E f)
    (hd : m.net.Flat D.base) : n.net.Flat E.base :=
  h.flat_extd (by intro _; rw [← hf.base]; rfl) hd

theorem eval_qMean_follows (h : m.Matches n e f g)
    {D : QColumn ι X} {E : QColumn κ X'} {x y}
    (hf : (D.probe x).Follows (E.probe y) f) (i : I) :
    (n.net.qMean E.base (e i)).eval y = (m.net.qMean D.base i).eval x := by
  have hh : (E.base.probe y).pull f = D.base.probe x := hf.base
  rw [Net.eval_qMean, h.wt_map, Net.eval_qMean, ← hh, Net.dw, ← h.hi, ← h.lo]
  rfl

end Mural.Matches

theorem Mural.Columns.qMean [G.Full] [Finite I]
    {m : Mural I X Y} {s : Sheet X} {t : Sheet Y} {e : s.idx ≃ t.idx}
    {n : Mural I s.obj t.obj} (h : m.Columns s t e n)
    {D : QColumn ι X} (hd : m.net.QFlat D.base)
    {i : I} (hi : n.net.wt i ≠ 0) :
    n.net.qMean (D.d s) i = m.net.qMean D.base i := by
  refine QHerm.ext_eval fun x => mul_left_cancel₀ hi ?_
  rw [Net.wt_mul_eval_qMean, h.wt, mul_assoc, Net.wt_mul_eval_qMean]
  exact h.dw (D := D.probe x) (hd.probe x) i

namespace C11

variable [G.Tensor] [G.Full] [G.TensorFlat] [G.TensorVol] [DecidableEq ι]
variable [Finite J] {m : Mural J X Y}

omit [G.Full] in
theorem Book.wt (b : Book m) (w : Duo X Y ι) (j : w.idx → J) :
    (b.mur w).net.wt j = ∏ i, m.net.wt (j i) := by
  induction w using Duo.induction with
  | one =>
    rw [← b.one.wt_map]
    change _ = ∏ i : Unit, m.net.wt (j i)
    rw [Fintype.prod_unique]
    rfl
  | perm u v e hu =>
    obtain ⟨k, rfl⟩ := (u.permCells v.toShape e).surjective j
    rw [(b.perm u v e).wt_map, hu]
    refine Fintype.prod_equiv e _ _ (fun i => ?_)
    rw [Shape.permCells_apply, Equiv.symm_apply_apply]
  | add u v hu hv =>
    rw [← (b.add u v).wt_map, Mural.net_tens, Net.tens_wt, hu, hv]
    exact (Fintype.prod_sum_type (fun i => m.net.wt (j i))).symm

namespace Script.Warps

variable {S : Script X ι}

theorem qFlat (h : S.Warps) (b : Book m) (hm : m.net.QFlat S.base.base)
    (w : Duo X Y ι) :
    (b.mur w).net.QFlat (S.col w.left).base := by
  induction w using Duo.induction with
  | one =>
    exact .of_probe fun x =>
      (b.one (ι := ι)).symm.flat_follows (ColumnChart.Follows.refl (S.base.probe x)).symm (hm.probe x)
  | perm u v e hu =>
    exact .of_probe fun y =>
      (b.perm u v e).flat_follows (h.perm u.left v.left e y) (hu.probe _)
  | add u v hu hv =>
    refine .of_probe fun z => ?_
    rw [← Matrix.fromRows_toRows z]
    refine (b.add u v).symm.flat_follows (ColumnChart.Follows.refl
      ((S.col (u.add v).left).probe (Matrix.fromRows z.toRows₁ z.toRows₂))).symm ?_
    rw [Mural.net_tens]
    exact (h.grid u.left v.left _ _).flat_net (hu.probe _) (hv.probe _)

theorem qMean (h : S.Warps) (b : Book m) (hm : m.net.QFlat S.base.base)
    (w : Duo X Y ι) {j : w.idx → J} (hj : (b.mur w).net.wt j ≠ 0) :
    (b.mur w).net.qMean (S.col w.left).base j =
      w.shifts (m.net.qMean S.base.base) j := by
  induction w using Duo.induction with
  | one =>
    change _ = (Shape.one ι).shifts _ j
    rw [Shape.one_shifts]
    exact QHerm.ext_eval fun x =>
      ((b.one (ι := ι)).eval_qMean_follows
        (ColumnChart.Follows.refl (S.base.probe x)) j).symm
  | perm u v e hu =>
    obtain ⟨k, rfl⟩ := (u.permCells v.toShape e).surjective j
    rw [(b.perm u v e).wt_map] at hj
    refine QHerm.ext_eval fun y =>
      ((b.perm u v e).eval_qMean_follows (h.perm u.left v.left e y) k).trans ?_
    rw [hu hj]
    exact u.perm_eval_shifts v.toShape e _ k y
  | add u v hu hv =>
    rw [← (b.add u v).wt_map, Mural.net_tens] at hj
    refine QHerm.ext_eval fun z =>
      ((b.add u v).eval_qMean_follows
        (ColumnChart.Follows.refl ((S.col (u.add v).left).probe z)) j).symm.trans ?_
    rw [Mural.net_tens, ← Matrix.fromRows_toRows z]
    refine ((h.grid u.left v.left z.toRows₁ z.toRows₂).eval_qMean
      (h.qFlat b hm u) (h.qFlat b hm v) hj).trans ?_
    rw [Net.tens_wt, mul_ne_zero_iff] at hj
    rw [hu hj.1, hv hj.2]
    exact (u.add_eval_shifts v.toShape _ j _ _).symm

theorem qFlat_columns (h : S.Warps) (b : Book m) (hm : m.net.QFlat S.base.base)
    (w : Duo X Y ι) {s : Sheet w.left.obj} {t : Sheet w.right.obj} {e : s.idx ≃ t.idx}
    {n} (hc : (b.mur w).Columns s t e n) :
    n.net.QFlat ((S.col w.left).d s) :=
  hc.qflat (h.qFlat b hm w)

theorem qMean_columns (h : S.Warps) (b : Book m) (hm : m.net.QFlat S.base.base)
    (w : Duo X Y ι) {s : Sheet w.left.obj} {t : Sheet w.right.obj} {e : s.idx ≃ t.idx}
    {n} (hc : (b.mur w).Columns s t e n)
    {j : w.idx → J} (hj : n.net.wt j ≠ 0) :
    n.net.qMean ((S.col w.left).d s) j =
      w.shifts (m.net.qMean S.base.base) j := by
  rw [hc.qMean (h.qFlat b hm w) hj]
  rw [hc.wt, mul_ne_zero_iff] at hj
  exact h.qMean b hm w hj.2

end Script.Warps
end C11
end OAI.NumberTheory.BSD
