module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-! Scalars with stack sums and arrows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


variable {K : Type*} [Field K] [C.Linear K]

namespace Ob

variable (X Y : C.Ob)

theorem sca_sum (s : Finset ι) (a : ι → K) :
    X.sca (∑ i ∈ s, a i) = X.sum X s (fun i => X.sca (a i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, sca_add, ih,
      sum_insert (f := fun i => X.sca (a i)) hi (X.sca_on _)]

theorem sca_sumAll [Fintype ι] (a : ι → K) :
    X.sca (∑ i, a i) = X.sumAll X (fun i => X.sca (a i)) := by
  rw [sca_sum, sumAll_eq]

theorem sum_const_smul (s : Finset ι) (a : K) (f : ι → C.Arr) :
    X.sum Y s (fun i => a • f i) = a • X.sum Y s f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert' X Y hi, ih, sum_insert' X Y hi, Arr.smul_comp, Arr.comp_smul, Arr.smul_add]

theorem sumAll_const_smul [Finite ι] (a : K) (f : ι → C.Arr) :
    X.sumAll Y (fun i => a • f i) = a • X.sumAll Y f := by
  let := Fintype.ofFinite ι
  rw [sumAll_eq, sumAll_eq, sum_const_smul]

end Ob

theorem Arr.sum_smul_arr (s : Finset ι) (a : ι → K) (f : C.Arr) :
    (∑ i ∈ s, a i) • f = f.src.sum f.tgt s (fun i => a i • f) := by
  rw [← Arr.sca_comp _ rfl, Ob.sca_sum, Ob.sum_comp _ (a := f) ⟨rfl,rfl⟩]
  rfl

namespace Stack

variable [Finite ι] [Finite κ] (s t : C.Stack ι) (X : C.Ob)

theorem lift_smul (a : K) (f : ι → C.Arr) :
    s.lift X (fun i => a • f i) = a • s.lift X f := by
  simp only [lift, Arr.comp_smul, Ob.sumAll_const_smul]

theorem desc_smul (a : K) (f : ι → C.Arr) :
    s.desc X (fun i => a • f i) = a • s.desc X f := by
  simp only [desc, Arr.smul_comp, Ob.sumAll_const_smul]

theorem diag_smul (a : K) (f : ι → C.Arr) :
    s.diag t (fun i => a • f i) = a • s.diag t f := by
  simp only [diag, Arr.smul_comp, Arr.comp_smul, Ob.sumAll_const_smul]

theorem mat_smul (u : C.Stack κ) (a : K) (f : κ → ι → C.Arr) :
    s.mat u (fun j i => a • f j i) = a • s.mat u f := by
  simp only [mat, desc_smul, lift_smul]

theorem diag_sca (a : K) :
    s.diag s (fun i => (s.part i).sca a) = s.total.sca a := by
  simpa only [Arr.smul_id, s.diag_id] using s.diag_smul s a (fun i => (s.part i).id)

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
