module

public import OAI.NumberTheory.BSD.C11.GradeColumn.QDefs
public import OAI.NumberTheory.BSD.C11.GradeColumn.Sheet
public import OAI.NumberTheory.BSD.C11.Mural.QDegree

/-! # Quaternionic column Murals -/

public section

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open scoped RealInnerProductSpace Matrix Quaternion

namespace OAI.NumberTheory.BSD.Mural.Columns

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {ι α : Type} [PartialOrder ι] [Finite ι] [Fintype α] {m : Mural ι X Y}
variable {s : Sheet X} {t : Sheet Y} {e : s.idx ≃ t.idx}
variable {n : Mural ι s.obj t.obj} (h : m.Columns s t e n)
variable {D : QColumn α X} (hd : m.net.QFlat D.base)
include h hd

lemma qflat : n.net.QFlat (D.d s) :=
  fun A hA => h.flat (D := D.scalar A hA) (hd.scalar A hA)

lemma qd (L : LowerSet ι) :
    (D.d s).d (n.net L) = (Nat.card s.idx : ℝ) • D.base.d (m.net L) := by
  apply QHerm.ext_eval
  intro x
  have eq := h.d (D := D.probe x) (hd.probe x) L
  rw [QColumn.d_probe, QColumn.base_probe, QDegree.d_probe, QDegree.d_probe] at eq
  rw [eq, QHerm.eval_smul]

end OAI.NumberTheory.BSD.Mural.Columns

namespace OAI.NumberTheory.BSD

variable {C : Stage} [C.Full] {X X' : C.Obj}
variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Fintype ι] [Fintype κ]
variable {α β : Type} [Fintype α] [Fintype β]

namespace QDegree.Grades

variable {D : QDegree α X.Cut} {E : QDegree α X'.Cut}
variable {m : Mural ι X X'} {p : ι → QHerm α}

lemma of_probe
    (h : ∀ x, (D.probe x).Grades (E.probe x) m (fun i => (p i).eval x)) :
    D.Grades E m p := by
  have g := D.grades_grade m (.of_probe fun x => (h x).flat) p
  have he : E = _ := QDegree.ext_probe _ _ fun x => (h x).unique (g.probe x)
  rw [he]
  exact g

lemma linearize (g : D.Grades E m p) (e : ι ≃ κ) (he : Monotone e) :
    D.Grades E (m.linearize e he) (p ∘ e.symm) :=
  fun A hA => (g.scalar A hA).linearize e he

end QDegree.Grades

namespace QColumn

variable {D : QColumn α X} {D' : QColumn α X'}
variable {m : Mural ι X X'} {p : ι → QHerm α}

namespace Grades

lemma of_probe
    (h : ∀ x, (D.probe x).Grades (D'.probe x) m (fun i => (p i).eval x)) :
    D.Grades D' m p where
  scalar A hA := ⟨fun {s t _ _} hc =>
    (QDegree.Grades.of_probe (D := D.d s) (E := D'.d t) (p := p)
      (fun x => (h x).columns hc)).scalar A hA⟩

variable (h : D.Grades D' m p)
include h

lemma unique {F} (h' : D.Grades F m p) : D' = F :=
  ext_probe D' F fun x => (h.probe x).unique (h'.probe x)

lemma sheet (s t e) :
    (D.d s).Grades (D'.d t) (m.sheet s t e) p :=
  h.columns (m.columns_sheet s t e)

lemma of_matches {n : Mural κ X X'} {q : κ → QHerm α} {r : ι ≃o κ}
    (hm : m.Matches n r (.refl _) (.refl _)) (hq : ∀ i, q (r i) = p i) :
    D.Grades D' n q where
  scalar A hA := (h.scalar A hA).of_matches hm (by intro i; rw [hq])

lemma rebase (M : Matrix α β ℍ) :
    (D.rebase M).Grades (D'.rebase M) m (fun i => (p i).cong Mᴴ) where
  scalar A hA := by
    rw [scalar_rebase, scalar_rebase]
    simpa only [QHerm.inner_cong_right] using h.scalar _ (QHerm.cong_nonneg hA M)

lemma copies (J : Type) [Finite J] :
    (D.copies J).Grades (D'.copies J) (m.cp J) p :=
  h.columns (m.columns_cp _)

lemma closed (hc : D.Closed) : D'.Closed :=
  fun t => (h.sheet (.copies X t.idx) t (.refl _)).closed (hc _)

lemma linearize (e : ι ≃ κ) (he : Monotone e) :
    D.Grades D' (m.linearize e he) (p ∘ e.symm) where
  scalar A hA := (h.scalar A hA).linearize e he

end Grades

lemma Integral.grades {f : X ⟶ₒ X} {g : X' ⟶ₒ X'}
    (hi : D.Integral f) (h : D.Grades D' m p) (ht : m.Tracks m id f g) :
    D'.Integral g :=
  fun x => (hi x).grades (h.probe x) ht

lemma Scalars.grades {K : Type*} [Semiring K] {S : C.Scalars K}
    (hs : D.Scalars S) (h : D.Grades D' m p) : D'.Scalars S :=
  fun r => (hs r).grades h (m.tracks_scalar S r)

section
variable (D m p) (d : (t : Sheet X') → QDegree α t.obj.Cut)

lemma exists_of_copies
    (hd : ∀ t, (D.d (Sheet.copies X t.idx)).Grades (d t)
      (m.sheet (Sheet.copies X t.idx) t (.refl _)) p) :
    ∃ F : QColumn α X', F.d = d ∧ D.Grades F m p := by
  have hv (x : QCol α) : IsColumnChart (fun t => (d t).probe x) := by
    obtain ⟨E, hE, _⟩ := (D.probe x).exists_of_copies m (fun i => (p i).eval x)
      (fun t => (d t).probe x) (fun t => (hd t).probe x)
    rw [← hE]
    exact E.valid
  let F : QColumn α X' := ⟨d, hv⟩
  refine ⟨F, rfl, ⟨fun A hA => ?_⟩⟩
  obtain ⟨E, hE, hg⟩ := (D.scalar A hA).exists_of_copies m (fun i => ⟪p i, A⟫)
    (fun t => (d t).scalar A hA) (fun t => (hd t).scalar A hA)
  have : E = F.scalar A hA := ColumnChart.ext _ _ (congrFun hE)
  exact this ▸ hg

end

variable (D m) (h : m.net.QFlat D.base) (q : ι → QHerm α)
include h

lemma exists_grades : ∃ F, D.Grades F m q := by
  have hd (t : Sheet X') := (D.d _).grades_grade _
    ((m.columns_sheet (.copies X t.idx) t (.refl _)).qflat h) q
  obtain ⟨F, _, g⟩ := D.exists_of_copies m q _ hd
  exact ⟨F, g⟩

/-- Grade a quaternionic column chart, subtracting shifts q. -/
def grade : QColumn α X' := (D.exists_grades m h q).choose

lemma grades_grade : D.Grades (D.grade m h q) m q :=
  (D.exists_grades m h q).choose_spec

lemma base_grade : (D.grade m h q).base = D.base.grade m h q :=
  (D.grades_grade m h q).base.eq_grade

lemma d_grade (s t e) :
    (D.grade m h q).d t = (D.d s).grade (m.sheet s t e)
      ((m.columns_sheet s t e).qflat h) q :=
  ((D.grades_grade m h q).sheet s t e).eq_grade

lemma copies_grade (J : Type) [Finite J] :
    (D.grade m h q).copies J = (D.copies J).grade (m.cp J)
      ((m.columns_cp J).qflat h) q :=
  ((D.grades_grade m h q).copies J).eq_grade

lemma scalar_grade (A hA) :
    (D.grade m h q).scalar A hA =
      (D.scalar A hA).grade m (h.scalar A hA) (fun i => ⟪q i, A⟫) :=
  ((D.grades_grade m h q).scalar A hA).eq_grade

lemma probe_grade (x) :
    (D.grade m h q).probe x =
      (D.probe x).grade m (h.probe x) (fun i => (q i).eval x) :=
  ((D.grades_grade m h q).probe x).eq_grade

omit h
variable {D m}

lemma Grades.eq_grade (g : D.Grades D' m p) : D' = D.grade m g.flat p :=
  g.unique (D.grades_grade m _ p)

end QColumn
end OAI.NumberTheory.BSD
