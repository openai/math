module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import Mathlib.Algebra.Algebra.Pi
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
Diagonal actions in bundled form.

* `s.diagHom t f`: bundled diagonal.
* `s.diagEnd`, `s.diagAlg K`: ring and algebra homs from endomorphisms of parts to total.
* `X.endCols ι`, `X.endColsAlg ι K`: diagonal action on columns.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} {ι : Type*} [Finite ι]

namespace Stack

variable (s t v : C.Stack ι)
variable (f f' : ∀ i, (s.part i).Hom (t.part i)) (g : ∀ i, (t.part i).Hom (v.part i))

/-- Bundled diagonal. -/
def diagHom : s.total.Hom t.total :=
  ⟨s.diag t (fun i => (f i).arr), ⟨rfl,rfl⟩⟩

theorem arr_diagHom : (s.diagHom t f).arr = s.diag t (fun i => (f i).arr) := rfl

@[simp] theorem diagHom_zero : s.diagHom t 0 = 0 := Ob.Hom.ext (s.diag_zero t)

theorem diagHom_add : s.diagHom t (f + f') = s.diagHom t f + s.diagHom t f' :=
  Ob.Hom.ext (s.diag_add t (fun i => (f i).par (f' i)))

@[simp] theorem diagHom_neg : s.diagHom t (-f) = -(s.diagHom t f) :=
  Ob.Hom.ext (s.diag_neg t (fun i => (f i).arr))

theorem diagHom_sub : s.diagHom t (f - f') = s.diagHom t f - s.diagHom t f' :=
  Ob.Hom.ext (s.diag_sub t (fun i => (f i).par (f' i)))

theorem diagHom_sum {α : Type*} (u : Finset α)
    (a : α → ∀ i, (s.part i).Hom (t.part i)) :
    s.diagHom t (∑ i ∈ u, a i) = ∑ i ∈ u, s.diagHom t (a i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, diagHom_add, ih, Finset.sum_insert hi]

@[simp] theorem diagHom_one : s.diagHom s 1 = 1 := Ob.Hom.ext s.diag_id

theorem diagHom_comp :
    s.diagHom v (fun i => (g i).comp (f i)) = (t.diagHom v g).comp (s.diagHom t f) :=
  Ob.Hom.ext (s.diag_comp_diag t v (fun i => (f i).on) (fun i => (g i).arr)).symm

theorem diagHom_inc (i) :
    (s.diagHom t f).arr ⊚ s.inc i = t.inc i ⊚ (f i).arr :=
  s.diag_inc t (fun i => (f i).on) i

theorem pr_diagHom (i) :
    t.pr i ⊚ (s.diagHom t f).arr = (f i).arr ⊚ s.pr i :=
  s.pr_diag t (fun i => (f i).on) i

theorem diagHom_injective : Function.Injective (s.diagHom t) := by
  intro f g h
  funext i
  apply Ob.Hom.ext
  apply (t.mono_inc i).cancel (by simp) (by simp)
  rw [← s.diagHom_inc t, ← s.diagHom_inc t, h]

def diagEnd : (∀ i, (s.part i).End) →+* s.total.End where
  toFun := s.diagHom s
  map_one' := s.diagHom_one
  map_mul' x y := s.diagHom_comp s s y x
  map_zero' := s.diagHom_zero s
  map_add' := s.diagHom_add s

variable (a : ∀ i, (s.part i).End)

theorem diagEnd_apply : s.diagEnd a = s.diagHom s a := rfl

theorem arr_diagEnd : (s.diagEnd a).arr = s.diag s (fun i => (a i).arr) := rfl

theorem diagEnd_injective : Function.Injective s.diagEnd := s.diagHom_injective s

theorem diagEnd_center (z : C.Center) :
    s.diagEnd (fun i => (s.part i).center z) = s.total.center z := by
  apply Ob.Hom.ext
  refine s.inc_ext (Ob.Hom.on _) (Ob.Hom.on _) (fun i => ?_)
  rw [diagEnd_apply, diagHom_inc]
  exact z.natural_on (s.inc_on i)

variable {K : Type*} [Field K] [C.Linear K]

theorem diagHom_smul (c : K) : s.diagHom t (c • f) = c • s.diagHom t f := by
  apply Ob.Hom.ext
  refine s.inc_ext (Ob.Hom.on _) (Ob.Hom.on _) (fun i => ?_)
  rw [Ob.Hom.arr_smul, Arr.smul_comp, diagHom_inc, diagHom_inc, ← Arr.comp_smul]
  rfl

theorem diagEnd_algebraMap (c : K) :
    s.diagEnd (algebraMap K _ c) = algebraMap K _ c :=
  s.diagEnd_center (C.scalar K c)

variable (K)

def diagAlg : (∀ i, (s.part i).End) →ₐ[K] s.total.End where
  __ := s.diagEnd
  commutes' := s.diagEnd_algebraMap

theorem diagAlg_apply : s.diagAlg K a = s.diagEnd a := rfl

end Stack

namespace Ob
variable {X Y Z : C.Ob}
variable (ι)

namespace Hom

variable (f f' : X.Hom Y) (g : Y.Hom Z)

theorem cols_eq : f.cols ι = (X.colsStack ι).diagHom (Y.colsStack ι) (fun _ => f) := rfl

@[simp] theorem cols_zero : (0 : X.Hom Y).cols ι = 0 :=
  (X.colsStack ι).diagHom_zero (Y.colsStack ι)

theorem cols_add : (f + f').cols ι = f.cols ι + f'.cols ι :=
  (X.colsStack ι).diagHom_add (Y.colsStack ι) (fun _ => f) (fun _ => f')

@[simp] theorem cols_neg : (-f).cols ι = -(f.cols ι) :=
  (X.colsStack ι).diagHom_neg (Y.colsStack ι) (fun _ => f)

theorem cols_sub : (f - f').cols ι = f.cols ι - f'.cols ι :=
  (X.colsStack ι).diagHom_sub (Y.colsStack ι) (fun _ => f) (fun _ => f')

theorem cols_sum {α : Type*} (u : Finset α) (a : α → X.Hom Y) :
    (∑ i ∈ u, a i).cols ι = ∑ i ∈ u, (a i).cols ι := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, cols_add, ih, Finset.sum_insert hi]

@[simp] theorem cols_one : (1 : X.End).cols ι = 1 :=
  (X.colsStack ι).diagHom_one

theorem cols_comp : (g.comp f).cols ι = (g.cols ι).comp (f.cols ι) :=
  (X.colsStack ι).diagHom_comp (Y.colsStack ι) (Z.colsStack ι) (fun _ => f) (fun _ => g)

theorem cols_mul (a b : X.End) : (a * b).cols ι = a.cols ι * b.cols ι :=
  cols_comp ι b a

theorem cols_inc (i) :
    (f.cols ι).arr ⊚ (X.colsStack ι).inc i = (Y.colsStack ι).inc i ⊚ f.arr :=
  (X.colsStack ι).diagHom_inc (Y.colsStack ι) (fun _ => f) i

theorem pr_cols (i) :
    (Y.colsStack ι).pr i ⊚ (f.cols ι).arr = f.arr ⊚ (X.colsStack ι).pr i :=
  (X.colsStack ι).pr_diagHom (Y.colsStack ι) (fun _ => f) i

theorem cols_injective [Nonempty ι] :
    Function.Injective (fun f : X.Hom Y => f.cols ι) := by
  intro f g h
  simp only [cols_eq] at h
  exact congrFun ((X.colsStack ι).diagHom_injective _ h) (Classical.arbitrary ι)

variable {K : Type*} [Field K] [C.Linear K]

theorem cols_smul (c : K) : (c • f).cols ι = c • f.cols ι :=
  (X.colsStack ι).diagHom_smul (Y.colsStack ι) (fun _ => f) c

theorem cols_algebraMap (c : K) :
    (algebraMap K X.End c).cols ι = algebraMap K _ c :=
  (X.colsStack ι).diagEnd_algebraMap c

end Hom

-- explicit order: X, ι
def endCols (X : C.Ob) (ι : Type*) [Finite ι] : X.End →+* (X.cols ι).End where
  toFun a := a.cols ι
  map_zero' := Hom.cols_zero ι
  map_one' := Hom.cols_one ι
  map_add' := Hom.cols_add ι
  map_mul' := Hom.cols_mul ι

variable (X)
theorem endCols_apply (a : X.End) : X.endCols ι a = a.cols ι := rfl

theorem endCols_injective [Nonempty ι] : Function.Injective (X.endCols ι) :=
  Hom.cols_injective ι

def endColsAlg (X : C.Ob) (ι : Type*) [Finite ι] (K : Type*) [Field K] [C.Linear K] :
    X.End →ₐ[K] (X.cols ι).End where
  __ := X.endCols ι
  commutes' := Hom.cols_algebraMap ι

theorem endColsAlg_apply (K : Type*) [Field K] [C.Linear K] (a : X.End) :
    X.endColsAlg ι K a = a.cols ι := rfl

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
