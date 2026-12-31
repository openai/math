module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.LMS.Sections

/-!
# Disintegration of the local system into evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] (v : R.Place)

open MeasureTheory

/-- Sections coming directly from lattices. -/
def LatSection (A : Row R.B) (x : v.system A) (f : (e : v.Eval) → e.system A) : Prop :=
  ∃ a : v.Lat A.bdl, a.pt = x ∧ (fun e => e.pt a) = f

theorem sectionsInputs : v.system.SectionsInputs v.law Eval.system v.LatSection where
  zero _ := ⟨0, Lat.pt_zero, funext fun _ => Eval.pt_zero ..⟩
  shift := by
    rintro _ _ _ ⟨x, rfl, rfl⟩ r
    exact ⟨_, Lat.pt_shift x r, funext fun _ => Eval.pt_shift ..⟩
  act := by
    rintro _ _ i _ _ ⟨x, rfl, rfl⟩
    exact ⟨_, (Lat.act_pt x i).symm, funext fun _ => (Eval.act_pt ..).symm⟩
  sup := by
    rintro _ _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
    exact ⟨_, Lat.pt_sup x y, funext fun _ => Eval.pt_sup ..⟩
  inf := by
    rintro _ _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
    exact ⟨_, Lat.pt_inf x y, funext fun _ => Eval.pt_inf ..⟩
  sum := by
    rintro _ _ h _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
    exact ⟨_, (Lat.sum_pt x y h).symm, funext fun _ => (Eval.sum_pt ..).symm⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
    exact ⟨_, (Lat.mul_pt x y).symm, funext fun _ => (Eval.mul_pt ..).symm⟩
  bounded := by
    rintro _ _ _ ⟨x, rfl, _⟩
    exact x.isScalarBound_pt
  dense A := by
    refine Dense.mono ?_ (v.denseRange_pt A)
    rintro _ ⟨x, rfl⟩
    exact ⟨_, x, rfl, rfl⟩
  continuous_rk := by
    rintro _ _ _ ⟨x, rfl, rfl⟩
    simp_rw [Eval.rank_pt]
    exact (Eval.continuous_value x).div_const _
  integral_rk := by
    rintro _ _ _ ⟨x, rfl, rfl⟩
    simp_rw [Eval.rank_pt]
    rw [integral_div, integral_value, Lat.rank_pt]

variable [LMS.HaveSections.{0,0}]

def sections : v.system.Sections v.law Eval.system :=
  (LMS.exists_sections v.sectionsInputs).choose

theorem sections_generatedBy : v.sections.GeneratedBy v.LatSection :=
  (LMS.exists_sections v.sectionsInputs).choose_spec

theorem allBounded [Complete R] : v.sections.AllBounded := by
  intro A x hx
  obtain ⟨a, rfl⟩ := (exists_pt_iff _).mpr hx
  exact (v.sections_generatedBy.exact_on ⟨a, rfl, rfl⟩).1

variable {v} {A : Row R.B}

theorem Lat.good_pt (x : v.Lat A.bdl) : v.sections.Good x.pt :=
  (v.sections_generatedBy.exact_on ⟨x, rfl, rfl⟩).1

theorem Lat.rep_pt (x : v.Lat A.bdl) (e : v.Eval) :
    v.sections.rep x.pt e = e.pt x :=
  congrFun (v.sections_generatedBy.exact_on ⟨x, rfl, rfl⟩).2 e

theorem dense_range_rep_good (e : v.Eval) (A : Row R.B) :
    DenseRange (fun x : {x : v.system A // v.sections.Good x} => v.sections.rep x.val e) := by
  refine Dense.mono ?_ (e.denseRange_pt A)
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, x.good_pt⟩, x.rep_pt e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
