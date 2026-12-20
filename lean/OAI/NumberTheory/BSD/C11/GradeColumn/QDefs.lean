module
public import OAI.NumberTheory.BSD.C11.GradeColumn.QGrades
public import OAI.NumberTheory.BSD.C11.GradeColumn.Defs
public import OAI.NumberTheory.BSD.C11.Script.QColumn
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-! # Quaternionic column grading predicate -/

@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.QColumn

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {ι κ : Type} [PartialOrder ι] [Fintype ι] [Fintype κ]

structure Grades (D : QColumn κ X) (E : QColumn κ Y)
    (m : Mural ι X Y) (q : ι → QHerm κ) : Prop where
  scalar (A hA) :
    (D.scalar A hA).Grades (E.scalar A hA) m (fun i => ⟪q i, A⟫)

namespace Grades

variable {D : QColumn κ X} {E : QColumn κ Y}
    {m : Mural ι X Y} {q : ι → QHerm κ}
    (h : D.Grades E m q)

include h

lemma columns {s : Sheet X} {t : Sheet Y} {e : s.idx ≃ t.idx}
    {n : Mural ι s.obj t.obj} (hc : m.Columns s t e n) :
    (D.d s).Grades (E.d t) n q :=
  fun A hA => (h.scalar A hA).columns hc

lemma base : D.base.Grades E.base m q := h.columns m.columns_one

lemma flat : m.net.QFlat D.base := h.base.flat

lemma probe (x) :
    (D.probe x).Grades (E.probe x) m (fun i => (q i).eval x) := by
  simpa only [QColumn.scalar_rankOne, QHerm.inner_rankOne] using h.scalar _ (QHerm.rankOne_nonneg x)

end Grades
end OAI.NumberTheory.BSD.QColumn
