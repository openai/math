module

public import OAI.NumberTheory.BSD.C11.Script.GradeBook
public import OAI.NumberTheory.BSD.C11.Script.BookTensor
import OAI.NumberTheory.BSD.C09.Chart.Follows
import OAI.NumberTheory.BSD.C11.GradeColumn.QSheet
import OAI.NumberTheory.BSD.C11.GradeColumn.Warp

/-!
# Grading scripts

Wordwise grading, including charge shifts, indeed gives a script.
This amounts to grading columns on words and checking independence
of word framings by permutation covariance.
-/

public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C11.Script

variable {G : Stage} [G.Tensor] [G.Full] {X Y : G.Obj}
variable {ι J : Type} [Fintype J] [PartialOrder J]
variable {m : Mural J X Y} {S : Script X ι} {T : Script Y ι}
variable {b : Book m} {q : J → QHerm ι}

variable [Fintype ι]

private theorem graded_perm (hc : S.Covariant)
    (u v : Duo X Y ι)
    {D : QColumn u.axis u.rightObj} {E : QColumn v.axis v.rightObj}
    (hu : (S.col u.left).Grades D (b.mur u) (u.shifts q))
    (hv : (S.col v.left).Grades E (b.mur v) (v.shifts q))
    (e : u.idx ≃ v.idx) (x : QCol v.axis) :
    (D.probe (x.submatrix (u.permAxis v.toShape e) id)).Follows
      (E.probe x) (u.right.permObj v.right e) :=
  (hc.perm u.left v.left e x).grades (hu.probe _) (hv.probe x)
    (b.perm u v e)
    (fun j => (u.perm_eval_shifts v.toShape e q j x).symm)

theorem Grading.covariant (h : S.Grading T b q) (hc : S.Covariant) :
    T.Covariant where
  perm u v e x :=
    graded_perm hc (u.onLeft X) (v.onLeft X) (h.col _) (h.col _) e x

theorem Grading.base [DecidableEq ι] (h : S.Grading T b q) : S.base.Grades T.base m q :=
  (h.col (.one X Y ι)).of_matches b.one (fun j => (Shape.one_shifts q j).symm)

theorem Warps.exists_grading [G.TensorFlat] [G.TensorVol] [Word.Coherence] [DecidableEq ι]
    (h : S.Warps) (b : Book m) (hm : m.net.QFlat S.base.base)
    (q : J → QHerm ι) :
    ∃ T, S.Grading T b q := by
  have hex (w : Duo X Y ι) :
      ∃ E, (S.col w.left).Grades E (b.mur w) (w.shifts q) :=
    (S.col w.left).exists_grades (b.mur w) (h.qFlat b hm w) (w.shifts q)
  choose E hE using hex
  refine ⟨⟨fun v => E (v.onLeft X)⟩, ⟨fun w => ?_⟩⟩
  change (S.col w.left).Grades (E (w.right.onLeft X)) _ _
  suffices E w = E (w.right.onLeft X) from this ▸ hE w
  refine QColumn.ext_probe _ _ fun x => ?_
  have h' : ((E w).probe (x.submatrix (w.permAxis w.toShape (.refl _)) id)).Follows
      ((E (w.right.onLeft X)).probe x) (w.right.permObj w.right (.refl _)) :=
    graded_perm h.toCovariant w _ (hE w) (hE (w.right.onLeft X)) (.refl _) x
  rw [Word.permObj_refl, Shape.permAxis_refl, ColumnChart.follows_refl] at h'
  exact h'

theorem Grading.probe_add [G.TensorFlat]
    (h : S.Grading T b q)
    (u v : Duo X Y ι) (x : QCol u.axis) (y : QCol v.axis) :
    ((S.col (u.add v).left).probe (Matrix.fromRows x y)).Grades
      ((T.col (u.add v).right).probe (Matrix.fromRows x y))
      ((b.mur u).tens (b.mur v))
      (fun ij => (u.shifts q ij.1).eval x + (v.shifts q ij.2).eval y) :=
  ((h.col (u.add v)).probe (Matrix.fromRows x y)).of_matches (b.add u v)
    (fun j => (u.add_eval_shifts v.toShape q j x y).symm)

omit [Fintype ι] in
theorem Grading.scalars (h : S.Grading T b q)
    {K : Type*} [Semiring K] {k : G.Scalars K}
    (hk : S.Scalars k) : T.Scalars k :=
  fun w => (hk _).grades (h.col (w.onLeft X))

theorem Grading.warps [G.TensorFlat] [G.TensorVol]
    (h : S.Grading T b q) (hw : S.Warps) : T.Warps where
  toCovariant := h.covariant hw.toCovariant
  warp u v x y :=
    (hw.warp (u.onLeft X).left (v.onLeft X).left x y).grades
      ((h.col (u.onLeft X)).probe x) ((h.col (v.onLeft X)).probe y)
      (h.probe_add (u.onLeft X) (v.onLeft X) x y)

end OAI.NumberTheory.BSD.C11.Script
