module
public import OAI.NumberTheory.BSD.C11.GradeColumn.Grades
public import OAI.NumberTheory.BSD.C09.Chart.Column

/-!
# Column grading predicate

To grade a column chart along `m`, ask the grading predicate on the
degrees of all sheets of the same size. This uses the Mural `n` on the
sheets given by `m` coordinatewise. We spell this out as a predicate
to avoid further dependencies.
-/

@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {C : Stage} {X Y : C.Obj}

namespace Mural

variable {ι : Type} [PartialOrder ι] [Finite ι]

def Columns (m : Mural ι X Y) (s : Sheet X) (t : Sheet Y)
    (e : s.idx ≃ t.idx) (n : Mural ι s.obj t.obj) : Prop :=
  ∀ i x y, n.Ink i x y ↔ ∀ j, m.Ink i (s.coord j x) (t.coord (e j) y)

lemma columns_one (m : Mural ι X Y) :
    m.Columns (.one X) (.one Y) (.refl _) m := by
  intro i x y
  constructor
  · intro h j
    rw [Sheet.coord_one, Sheet.coord_one]
    exact h
  · intro h
    have := h ()
    rw [Sheet.coord_one, Sheet.coord_one] at this
    exact this

end Mural

namespace ColumnChart

variable [C.Full] {ι : Type} [PartialOrder ι] [Fintype ι]

structure Grades (D : ColumnChart X) (E : ColumnChart Y)
    (m : Mural ι X Y) (q : ι → ℝ) : Prop where
  columns {s : Sheet X} {t : Sheet Y} {e : s.idx ≃ t.idx} {n : Mural ι s.obj t.obj} :
    m.Columns s t e n → (D.d s).Grades (E.d t) n q

variable {D : ColumnChart X} {E : ColumnChart Y} {m : Mural ι X Y} {q : ι → ℝ}

lemma Grades.base (h : D.Grades E m q) : D.base.Grades E.base m q :=
  h.columns m.columns_one

lemma Grades.flat (h : D.Grades E m q) : m.net.Flat D.base :=
  h.base.flat

end ColumnChart
end OAI.NumberTheory.BSD
