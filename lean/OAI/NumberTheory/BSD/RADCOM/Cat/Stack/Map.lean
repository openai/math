module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-! Transport of finite biproducts under a Map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace AdditiveDomain
variable (P : C.Ob → Prop) [AdditiveDomain P]

private theorem fin {n} (X : Fin n → C.Ob) (h : ∀ i, P (X i)) : P (Stack.fin X).total := by
  induction n with
  | zero => rw [Stack.fin]; exact zero
  | succ n ih =>
    rw [Stack.fin]
    exact plus (h 0) (ih (fun i => X i.succ) fun i => h i.succ)

theorem total [Finite ι] (s : C.Stack ι) (h : ∀ i, P (s.part i)) : P s.total :=
  iso ((stack s.part).iso_compare s rfl)
    (fin P (fun i => s.part ((Finite.equivFin ι).symm i)) fun _ => h _)

end AdditiveDomain

variable {D : Sheet} {X Y : C.Ob}

namespace Map

variable (F : C.Map D)

@[wt] theorem dom_total [Finite ι] (s : C.Stack ι) (d : ∀ i, F.Dom (s.part i)) :
    F.Dom s.total :=
  AdditiveDomain.total _ s d

theorem dom_stack [Finite ι] (X : ι → C.Ob) (d : ∀ i, F.Dom (X i)) :
    F.Dom (stack X).total :=
  F.dom_total _ d

theorem dom_total_iff [Finite ι] [F.ClosedSub] (s : C.Stack ι) :
    F.Dom s.total ↔ ∀ i, F.Dom (s.part i) :=
  ⟨fun d i => by
    simpa only [s.src_inc] using
      ClosedSub.sub_closed (F := F) (s.mono_inc i) (by rwa [s.tgt_inc]),
    F.dom_total s⟩

theorem arr_sum (d : F.Dom X) (e : F.Dom Y)
    {s : Finset ι} {f : ι → C.Arr} (hf : ∀ i ∈ s, f i :ₒ X ⟶ Y) :
    F.arr (X.sum Y s f) = (F.ob X).sum (F.ob Y) s (fun i => F.arr (f i)) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Ob.sum_empty] using F.arr_zero d e
  | @insert i s hi ih =>
    have h := hf i (Finset.mem_insert_self ..)
    rw [Ob.sum_insert hi h, Ob.sum_insert hi (f := fun i => F.arr (f i)) (F.arr_on h),
      F.arr_add, ih _]
    · exact fun j hj => hf j (Finset.mem_insert_of_mem hj)
    all_goals simp [h.src, h.tgt, d, e]

theorem arr_sumAll [Finite ι] (d : F.Dom X) (e : F.Dom Y)
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ X ⟶ Y) :
    F.arr (X.sumAll Y f) = (F.ob X).sumAll (F.ob Y) (fun i => F.arr (f i)) := by
  let := Fintype.ofFinite ι
  simp only [Ob.sumAll_eq]
  exact F.arr_sum d e fun i _ => hf i

end Map

variable [Finite ι] [Finite κ]

namespace Stack

variable (s : C.Stack ι) (F : C.Map D)

/-- Transport a stack under a `Map`, given all parts in domain. -/
def send (d : ∀ i, F.Dom (s.part i)) : D.Stack ι where
  part i := F.ob (s.part i)
  total := F.ob s.total
  inc i := F.arr (s.inc i)
  pr i := F.arr (s.pr i)
  inc_on i := F.arr_on (s.inc_on i)
  pr_on i := F.arr_on (s.pr_on i)
  pr_inc i := by
    rw [← F.arr_comp, s.pr_inc, F.arr_id (d i)] <;> simp [d, F.dom_total s d]
  pr_inc_ne h := by
    rw [← F.arr_comp, s.pr_inc_ne h, F.arr_zero (d _) (d _)] <;> simp [d, F.dom_total s d]
  sum_inc_pr := by
    rw [← F.arr_id (F.dom_total s d), ← s.sum_inc_pr,
      F.arr_sumAll (F.dom_total s d) (F.dom_total s d)]
    · apply Ob.sumAll_congr
      intro i
      rw [F.arr_comp] <;> simp [d, F.dom_total s d]
    · simp

section
variable (d : ∀ i, F.Dom (s.part i))

@[simp, wt] theorem send_total : (s.send F d).total = F.ob s.total := rfl
@[simp, wt] theorem send_part : (s.send F d).part = fun i => F.ob (s.part i) := rfl
@[wt] theorem send_part_apply (i) : (s.send F d).part i = F.ob (s.part i) := rfl
@[simp] theorem send_inc (i) : (s.send F d).inc i = F.arr (s.inc i) := rfl
@[simp] theorem send_pr (i) : (s.send F d).pr i = F.arr (s.pr i) := rfl

theorem send_reindex (e : κ ≃ ι) :
    (s.reindex e).send F (fun i => d (e i)) = (s.send F d).reindex e := rfl

end

/-- Like `send`, but does not require a proof argument. -/
def via : D.Stack ι :=
  (if d : ∀ i, F.Dom (s.part i) then s.send F d else stack fun i => F.ob (s.part i)).copy
    (fun i => F.ob (s.part i)) (by split <;> rfl)

@[simp, wt] theorem via_part : (s.via F).part = fun i => F.ob (s.part i) := rfl
@[wt] theorem via_part_apply (i) : (s.via F).part i = F.ob (s.part i) := rfl

variable (d : ∀ i, F.Dom (s.part i))

theorem via_eq_send : s.via F = s.send F d := by
  apply Stack.ext <;> simp [via, Stack.copy, d]

include d

@[wt] theorem via_total : (s.via F).total = F.ob s.total := by rw [s.via_eq_send F d]; rfl

theorem via_inc (i) : (s.via F).inc i = F.arr (s.inc i) := by rw [s.via_eq_send F d]; rfl

theorem via_pr (i) : (s.via F).pr i = F.arr (s.pr i) := by rw [s.via_eq_send F d]; rfl

end Stack

namespace Map

variable (F : C.Map D)
variable (s t : C.Stack ι)

theorem arr_lift (d : ∀ i, F.Dom (s.part i)) (e : F.Dom X)
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ X ⟶ s.part i) :
    F.arr (s.lift X f) = (s.send F d).lift (F.ob X) (fun i => F.arr (f i)) := by
  unfold Stack.lift
  rw [F.arr_sumAll e (F.dom_total s d)]
  · apply Ob.sumAll_congr
    intro i
    simpa only [Stack.send_inc] using
      (F.arr_comp (g := s.inc i) (f := f i)
        (by simp [(hf i).tgt]) (by rwa [(hf i).src]) (by simp [(hf i).tgt,d])
        (by simp [F.dom_total s d]))
  · exact fun i => ⟨(hf i).src,s.tgt_inc i⟩

theorem arr_desc (d : ∀ i, F.Dom (s.part i)) (e : F.Dom X)
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ X) :
    F.arr (s.desc X f) = (s.send F d).desc (F.ob X) (fun i => F.arr (f i)) := by
  unfold Stack.desc
  rw [F.arr_sumAll (F.dom_total s d) e]
  · apply Ob.sumAll_congr
    intro i
    rw [F.arr_comp]
    · rfl
    all_goals simp [(hf i).src,(hf i).tgt,d,e,F.dom_total s d]
  · exact fun i => ⟨s.src_pr i,(hf i).tgt⟩

theorem arr_diag (d : ∀ i, F.Dom (s.part i)) (e : ∀ i, F.Dom (t.part i))
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    F.arr (s.diag t f) = (s.send F d).diag (t.send F e) (fun i => F.arr (f i)) := by
  unfold Stack.diag
  rw [F.arr_sumAll (F.dom_total s d) (F.dom_total t e)]
  · apply Ob.sumAll_congr
    intro i
    rw [F.arr_comp, F.arr_comp]
    · rfl
    all_goals simp [(hf i).src,(hf i).tgt,d,e,F.dom_total s d,F.dom_total t e]
  · simp

theorem arr_mat (u : C.Stack κ) (d : ∀ i, F.Dom (s.part i)) (e : ∀ j, F.Dom (u.part j))
    {f : κ → ι → C.Arr} (hf : ∀ j i, f j i :ₒ s.part i ⟶ u.part j) :
    F.arr (s.mat u f) = (s.send F d).mat (u.send F e) (fun j i => F.arr (f j i)) := by
  unfold Stack.mat
  rw [F.arr_lift u e (F.dom_total s d)]
  · exact congrArg ((u.send F e).lift _) (funext fun j => F.arr_desc s d (e j) (hf j))
  · simp

theorem arr_compare (d : ∀ i, F.Dom (s.part i)) (e : ∀ i, F.Dom (t.part i))
    (h : s.part = t.part) :
    F.arr (s.compare t) = (s.send F d).compare (t.send F e) := by
  unfold Stack.compare
  rw [F.arr_diag s t d e]
  · simp only [Stack.send_part, F.arr_id (d _)]
  · simp [h]

theorem cut_stack_box [F.PP] (d : ∀ i, F.Dom (s.part i))
    {U : ι → C.Cut} (h : ∀ i, U i ≤ (s.part i).full) :
    F.cut (s.box U) = (s.send F d).box (fun i => F.cut (U i)) := by
  let := Fintype.ofFinite ι
  rw [Stack.box_eq, Stack.box_eq, F.cut_finset_sup]
  refine Finset.sup_congr rfl (fun i _ => ?_)
  rw [F.cut_map, Stack.send_inc] <;> simp [d, F.dom_total s d, h]

theorem via_reindex (e : κ ≃ ι) (d : ∀ i, F.Dom (s.part i)) :
    (s.reindex e).via F = (s.via F).reindex e := by
  rw [s.via_eq_send F d, ← s.send_reindex, Stack.via_eq_send]

variable [F.StrictAdd]

theorem via_cons {n} (X : C.Ob) (p : C.Stack (Fin n))
    (d : F.Dom X) (e : ∀ i, F.Dom (p.part i)) :
    (Stack.cons X p).via F = Stack.cons (F.ob X) (p.via F) := by
  have h : ∀ i, F.Dom ((Stack.cons X p).part i) := by
    intro i
    cases i using Fin.cases
    · exact d
    · exact e _
  rw [Stack.via_eq_send _ F h, p.via_eq_send F e]
  apply Stack.ext_inc
  · funext i
    cases i using Fin.cases <;> rfl
  · exact F.ob_plus d (F.dom_total p e)
  · funext i
    cases i using Fin.cases
    · exact F.arr_inl d (F.dom_total p e)
    · rename_i i
      change F.arr (X.inr _ ⊚ p.inc i) = (F.ob X).inr _ ⊚ F.arr (p.inc i)
      rw [F.arr_comp, F.arr_inr d (F.dom_total p e)]
      all_goals first | rfl | simp [e,F.dom_total p e,F.dom_plus d (F.dom_total p e)]

theorem via_fin {n} (X : Fin n → C.Ob) (d : ∀ i, F.Dom (X i)) :
    (Stack.fin X).via F = Stack.fin (fun i => F.ob (X i)) := by
  induction n with
  | zero =>
    rw [Stack.fin, Stack.fin, Stack.via_eq_send _ F (fun i => Fin.elim0 i)]
    exact Stack.ext_inc _ _ (funext fun i => Fin.elim0 i) F.ob_zero
      (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [Stack.fin, Stack.fin, F.via_cons _ _ (d 0),
      ih (fun i => X i.succ) (fun i => d i.succ)]
    simp [d]

private theorem copy_self (p : ι → C.Ob) (h : s.part = p) :
    s.copy p h = s := by subst p; rfl

theorem via_stack (X : ι → C.Ob) (d : ∀ i, F.Dom (X i)) :
    (stack X).via F = stack (fun i => F.ob (X i)) := by
  simp only [stack, copy_self]
  rw [F.via_reindex, F.via_fin]
  · exact fun _ => d _
  · simp [d]

theorem send_stack (X : ι → C.Ob) (d : ∀ i, F.Dom (X i)) :
    (stack X).send F d = stack (fun i => F.ob (X i)) := by
  rw [← Stack.via_eq_send, F.via_stack X d]

@[wt] theorem ob_stack (X : ι → C.Ob) (d : ∀ i, F.Dom (X i)) :
    F.ob (stack X).total = (stack fun i => F.ob (X i)).total :=
  congrArg Stack.total (F.send_stack X d)

theorem arr_stack_inc (X : ι → C.Ob) (d : ∀ i, F.Dom (X i)) (i) :
    F.arr ((stack X).inc i) = (stack fun i => F.ob (X i)).inc i :=
  congrArg (fun r => Stack.inc r i) (F.send_stack X d)

theorem arr_stack_pr (X : ι → C.Ob) (d : ∀ i, F.Dom (X i)) (i) :
    F.arr ((stack X).pr i) = (stack fun i => F.ob (X i)).pr i :=
  congrArg (fun r => Stack.pr r i) (F.send_stack X d)

end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
