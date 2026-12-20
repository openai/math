module
public import OAI.NumberTheory.BSD.C11.GradeColumn.QFlat
public import OAI.NumberTheory.BSD.C11.GradeColumn.Grades
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-! # Quaternionic grading predicate -/

@[expose] public section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.QDegree

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {ι κ : Type} [PartialOrder ι] [Fintype ι] [Fintype κ]

def Grades (D : QDegree κ X.Cut) (E : QDegree κ Y.Cut)
    (m : Mural ι X Y) (q : ι → QHerm κ) : Prop :=
  ∀ A hA, (D.scalar A hA).Grades (E.scalar A hA) m (fun i => ⟪q i, A⟫)

namespace Grades

variable {D : QDegree κ X.Cut} {E : QDegree κ Y.Cut}
    {m : Mural ι X Y} {q : ι → QHerm κ}
    (h : D.Grades E m q)

include h

lemma scalar (A hA) :
    (D.scalar A hA).Grades (E.scalar A hA) m (fun i => ⟪q i, A⟫) := h _ _

lemma probe (x) :
    (D.probe x).Grades (E.probe x) m (fun i => (q i).eval x) := by
  simpa only [QDegree.scalar_rankOne, QHerm.inner_rankOne] using h _ (QHerm.rankOne_nonneg x)

lemma flat : m.net.QFlat D := fun A hA => (h A hA).flat

lemma unique {E' : QDegree κ Y.Cut} (h' : D.Grades E' m q) : E = E' :=
  QDegree.ext_probe E E' fun x => (h.probe x).unique (h'.probe x)

lemma reg (V : Y.Cut) :
    E.reg V ↔ m.Split V ∧ ∀ i, D.reg (m.back i V) :=
  (h 0 le_rfl).reg V

lemma d {V : Y.Cut} (hV : E.reg V) :
    E.d V = ∑ i, (D.d (m.back i V) - D.d (m.net.lo i) -
      (len (m.back i V) - len (m.net.lo i)) • q i) := by
  apply QHerm.ext_eval
  intro x
  rw [← QHerm.inner_rankOne, ← QHerm.inner_rankOne]
  rw [← QDegree.d_scalar E _ (QHerm.rankOne_nonneg x),
      (h _ (QHerm.rankOne_nonneg x)).d hV, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_left, real_inner_smul_left, inner_sub_left,
      QDegree.d_scalar, QDegree.d_scalar, mul_comm]

end Grades
end OAI.NumberTheory.BSD.QDegree
