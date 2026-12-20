module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sum
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom

/-! Typed and untyped sums of arrows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Ob.Hom
variable {X Y Z : C.Ob}

@[simp] theorem arr_sum (s : Finset ι) (f : ι → X.Hom Y) :
    (∑ i ∈ s, f i).arr = X.sum Y s fun i => (f i).arr := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih =>
    rw [Finset.sum_insert hn, arr_add, ih, Ob.sum_insert hn]
    exact (f i).on

theorem arr_sumAll [Fintype ι] (f : ι → X.Hom Y) :
    (∑ i, f i).arr = X.sumAll Y fun i => (f i).arr := by rw [arr_sum, Ob.sumAll_eq]

theorem comp_finset_sum (g : Y.Hom Z) (s : Finset ι) (f : ι → X.Hom Y) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by
  apply ext
  simp only [arr_comp, arr_sum, Ob.comp_sum X g.on]

theorem finset_sum_comp (s : Finset ι) (g : ι → Y.Hom Z) (f : X.Hom Y) :
    (∑ i ∈ s, g i).comp f = ∑ i ∈ s, (g i).comp f := by
  apply ext
  simp only [arr_comp, arr_sum, Ob.sum_comp Z f.on]

end Ob.Hom
end OAI.NumberTheory.BSD.RADCOM.Sheet
