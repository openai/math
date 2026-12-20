module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Scalar
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-! Columns as an additive PP functor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open scoped Classical


variable (C : Sheet) (ι : Type*) [Finite ι]

/-- The columns functor. -/
def colsFunctor : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := X.cols ι
  arr f := f.cols ι
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' X _ := Arr.cols_id ι X
  arr_add' _ _ p _ _ := Arr.cols_add ι p
  arr_comp' _ _ h _ _ _ := Arr.cols_comp ι h

namespace colsFunctor

instance : (C.colsFunctor ι).Total := ⟨fun _ => trivial⟩

def ppData : (C.colsFunctor ι).PPData where
  cut X U := (X.colsStack ι).box (fun _ => U)
  bot _ := Stack.box_bot _
  full {X} _ := (X.colsStack ι).box_full
  sup {X U V} _ _ _ := (X.colsStack ι).box_sup (fun _ => U) (fun _ => V)
  inf {X U V} _ _ _ := (X.colsStack ι).box_inf (fun _ => U) (fun _ => V)
  map {f U} _ _ _ := (Arr.map_cols_box ι (f := f) ⟨rfl,rfl⟩ (fun _ => U)).symm
  comap {f U} _ _ _ := (Arr.comap_cols_box ι (f := f) ⟨rfl,rfl⟩ (fun _ => U)).symm

instance : (C.colsFunctor ι).PP := (ppData C ι).pp

variable {C}

@[simp, wt] theorem ob (X : C.Ob) : (C.colsFunctor ι).ob X = X.cols ι := rfl
@[simp] theorem arr (f : C.Arr) : (C.colsFunctor ι).arr f = f.cols ι := rfl

theorem cut {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    (C.colsFunctor ι).cut U = (X.colsStack ι).box (fun _ => U) :=
  (ppData C ι).cut_eq trivial h

instance [Nonempty ι] : (C.colsFunctor ι).Reflects where
  le_of {X} _ {U V} hu hv h := by
    rw [cut ι hu, cut ι hv] at h
    exact ((X.colsStack ι).box_le_box_iff (U := fun _ => U) (fun _ => hu)).mp h
      (Classical.choice ‹Nonempty ι›)

end colsFunctor

variable {C} {K : Type*} [Field K] [C.Linear K] (X Y : C.Ob)

theorem Ob.colsMap_sca (a : K) :
    X.colsMap X ι (X.sca a) = (X.cols ι).sca a :=
  (X.colsStack ι).diag_sca a

theorem Arr.cols_sca (a : K) :
    (X.sca a).cols ι = (X.cols ι).sca a := by
  rw [cols_eq ι (X.sca_on a), Ob.colsMap_sca]

theorem Ob.colsMap_smul (ι : Type*) [Finite ι] (a : K) (f : C.Arr) :
    X.colsMap Y ι (a • f) = a • X.colsMap Y ι f :=
  (X.colsStack ι).diag_smul (Y.colsStack ι) a (fun _ => f)

theorem Arr.cols_smul (a : K) (f : C.Arr) :
    (a • f).cols ι = a • f.cols ι := by
  simp [cols, Ob.colsMap_smul]

instance : (C.colsFunctor ι).Linear K where
  sca X _ a := Arr.cols_sca ι X a

end OAI.NumberTheory.BSD.RADCOM.Sheet
