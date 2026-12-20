module
public import OAI.NumberTheory.BSD.C11.Mural.Degree
public import OAI.NumberTheory.BSD.C11.GradeColumn.QGrades
public import OAI.NumberTheory.BSD.C11.B.QOps

/-! # Quaternionic degrees on a grading -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Fintype ι] [Fintype κ]
variable {C : Stage} [C.Full] {X Y X' Y' : C.Obj}

open scoped RealInnerProductSpace

variable {K : Type} [Fintype K]

namespace Mural

variable (m : Mural ι X Y) (E : ∀ i, QDegree K (m.net.Cell i))

/-- Assemble quaternionic degrees on canonical cells. -/
def packQDegree : QDegree K Y.Cut :=
  .of (fun V => m.Split V ∧ ∀ i, (E i).reg (m.unpack V i))
    (fun V => ∑ i, (E i).d (m.unpack V i))
    ⟨m.split_bot, by simp⟩
    ⟨m.split_top, by rw [m.pack_gc.u_top]; exact fun i => (E i).reg_top⟩
    (fun h h' => ⟨h.1.inf h'.1, by
      rw [m.pack_gc.u_inf]
      exact fun i => (E i).reg_inf (h.2 i) (h'.2 i)⟩)
    (fun h h' => ⟨h.1.sup h'.1, by
      rw [h.1.unpack_sup h'.1]
      exact fun i => (E i).reg_sup (h.2 i) (h'.2 i)⟩)
    (by simp)
    (fun h h' => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        m.pack_gc.u_inf, h.1.unpack_sup h'.1]
      exact Finset.sum_le_sum fun i _ => (E i).supermod (h.2 i) (h'.2 i))
    (by
      choose c hc using fun i => (E i).bdd
      exact ⟨∑ i, c i, fun V h => Finset.sum_le_sum fun i _ => hc i _ (h.2 i)⟩)

theorem d_packQDegree {V} (h : (m.packQDegree E).reg V) :
    (m.packQDegree E).d V = ∑ i, (E i).d (m.unpack V i) := by
  classical
  exact ite_eq_left h

theorem scalar_packQDegree (A hA) :
    (m.packQDegree E).scalar A hA =
      m.packDegree (.pi fun i => (E i).scalar A hA) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) fun V h => ?_
  rw [QDegree.d_scalar, m.d_packQDegree E h, sum_inner]
  change (m.packDegree (.pi (fun i => (E i).scalar A hA))).reg V at h
  rw [m.d_packDegree _ h, Degree.d_pi _ h.2]
  simp only [QDegree.d_scalar]

end Mural

namespace QDegree

variable (D : QDegree K X.Cut) (m : Mural ι X Y) (h : m.net.QFlat D)
  (q : ι → QHerm K)

/-- Grade a quaternionic degree (subtracting q). -/
def grade : QDegree K Y.Cut :=
  m.packQDegree fun i => (D.interval (h.reg_lo _) (h.reg_hi _)).shift (-q i)

theorem scalar_grade (A hA) :
    (D.grade m h q).scalar A hA =
      (D.scalar A hA).grade m (h A hA) (fun i => ⟪q i,A⟫) := by
  simp only [grade, Mural.scalar_packQDegree, scalar_shift, scalar_interval, inner_neg_left]
  rfl

theorem grades_grade : D.Grades (D.grade m h q) m q := by
  intro A hA
  rw [scalar_grade]
  exact Degree.grades_grade ..

namespace Grades

variable {D m q} {E : QDegree K Y.Cut} (g : D.Grades E m q)

theorem eq_grade : E = D.grade m g.flat q :=
  g.unique (D.grades_grade m _ q)

theorem closed (g : D.Grades E m q) (hc : D.Closed) : E.Closed :=
  (closed_iff_scalar ..).mpr fun A hA => (g A _).closed (hc.scalar hA)

end Grades

theorem probe_grade (x) :
    (D.grade m h q).probe x =
      (D.probe x).grade m (h.probe x) (fun i => (q i).eval x) :=
  ((D.grades_grade m h q).probe x).eq_grade

theorem Closed.grade {D : QDegree K X.Cut} (hc : D.Closed) (m : Mural ι X Y)
    (h : m.net.QFlat D) (q) : (D.grade m h q).Closed :=
  (D.grades_grade m h q).closed hc

end QDegree
end OAI.NumberTheory.BSD
