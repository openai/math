module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-! Comparison squares. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Stack
open Arr
variable [Finite ι] [Finite κ] (s s' : C.Stack ι) (t t' : C.Stack κ)

theorem compare_square {a b : C.Arr}
    (hs : s.part = s'.part) (ht : t.part = t'.part)
    (ha : a :ₒ s.total ⟶ t.total) (hb : b :ₒ s'.total ⟶ t'.total)
    (h : ∀ i j, t.pr i ⊚ a ⊚ s.inc j = t'.pr i ⊚ b ⊚ s'.inc j) :
    t.compare t' ⊚ a = b ⊚ s.compare s' := by
  refine s.block_ext t' ((t.compare_on t').comp ha) (hb.comp (s.compare_on s')) fun i j => ?_
  rw [comp_assoc _ a, comp_assoc b, ← comp_assoc (t'.pr i), t.pr_compare t' ht,
    s.compare_inc s' hs, h]

theorem compare_diag (u u' : C.Stack ι) (hs : s.part = s'.part) (hu : u.part = u'.part)
    (f : ι → C.Arr) :
    u.compare u' ⊚ s.diag u f = s'.diag u' f ⊚ s.compare s' := by
  rw [compare_comp_diag _ _ _ hu, diag_comp_compare _ _ _ hs]

theorem inv_compare (hs : s.part = s'.part) : (s.compare s').inv = s'.compare s := by
  apply (s.iso_compare s' hs).inv_eq_of_left (by simp)
  rw [compare_comp_compare _ _ _ hs, compare_self, src_compare]

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
