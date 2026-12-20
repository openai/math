module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Arr

/-! Identities for subtraction of parallel arrows. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr

variable {C : Sheet} {f g h k : C.Arr}

theorem comp_sub (h : C.Arr) (p : f.Par g) : h ⊚ (f - g) = h ⊚ f - h ⊚ g := by
  change h ⊚ (f + -g) = h ⊚ f + -(h ⊚ g)
  rw [comp_add h (show f.Par (-g) from p), comp_neg]

theorem sub_comp (p : f.Par g) (h : C.Arr) : (f - g) ⊚ h = f ⊚ h - g ⊚ h := by
  change (f + -g) ⊚ h = f ⊚ h + -(g ⊚ h)
  rw [add_comp (show f.Par (-g) from p), neg_comp]

theorem sub_negate (p : f.Par g) : -(f - g) = g - f := by
  refine Arr.ext p.1 p.2 (fun x => ?_)
  rw [neg_apply, sub_apply p, sub_apply p.symm, neg_sub]

theorem sub_chain (p : f.Par g) (q : g.Par h) : (f - g) + (g - h) = f - h := by
  refine Arr.ext rfl rfl (fun x => ?_)
  rw [add_apply (show (f - g).Par (g - h) from ⟨p.1,p.2⟩),
    sub_apply p, sub_apply q, sub_apply (p.trans q), sub_add_sub_cancel]

theorem add_to_sub (p : f.Par g) : (f - g) + g = f := by
  refine Arr.ext rfl rfl (fun x => ?_)
  rw [add_apply (show (f-g).Par g from ⟨p.1,p.2⟩), sub_apply p, sub_add_cancel]

theorem sub_self_zero (f : C.Arr) : f - f = f.src.zero f.tgt := by
  refine Arr.ext rfl rfl (fun x => ?_)
  rw [sub_apply (Par.refl f), sub_self]
  rfl

theorem sub_sum_par (p : f.Par g) (q : h.Par k) (r : f.Par h) :
    f + h - (g + k) = (f - g) + (h - k) := by
  refine Arr.ext rfl rfl (fun x => ?_)
  rw [sub_apply (show (f + h).Par (g + k) from ⟨p.1,p.2⟩),
    add_apply (show (f - g).Par (h - k) from ⟨r.1,r.2⟩), sub_apply p, sub_apply q,
    add_apply r, add_apply (p.symm.trans (r.trans q)), add_sub_add_comm]

theorem neg_pair_sub (p : f.Par g) : -f - -g = g - f := by
  refine Arr.ext p.1 p.2 (fun x => ?_)
  rw [sub_apply (show (-f).Par (-g) from ⟨p.1,p.2⟩), sub_apply p.symm,
    neg_apply, neg_apply, neg_sub_neg]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
