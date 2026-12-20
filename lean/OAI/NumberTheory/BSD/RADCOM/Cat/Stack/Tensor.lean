module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sigma
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-! Distributing tensor over stacks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical

open Ob Arr Cut
variable [C.Tensor]

namespace Ob

variable {X Y V W : C.Ob} {d : Finset ι} {f : ι → C.Arr} {g : C.Arr}

theorem sum_mul_arr (hf : ∀ i ∈ d, f i :ₒ X ⟶ Y) (hg : g :ₒ V ⟶ W) :
    (X.sum Y d f) * g = (X * V).sum (Y * W) d fun i => f i * g := by
  induction d using Finset.induction_on with
  | empty => simp [hg.src, hg.tgt]
  | insert i d hn ih =>
    have hi := hf i (Finset.mem_insert_self ..)
    rw [sum_insert hn hi, add_mul_arr (by wt), ih,
      sum_insert (f := fun i => f i * g) hn (hi.mul hg)]
    exact fun j hj => hf j (Finset.mem_insert_of_mem hj)

theorem mul_sum_arr (hg : g :ₒ V ⟶ W) (hf : ∀ i ∈ d, f i :ₒ X ⟶ Y) :
    g * (X.sum Y d f) = (V * X).sum (W * Y) d fun i => g * f i := by
  induction d using Finset.induction_on with
  | empty => simp [hg.src, hg.tgt]
  | insert i d hn ih =>
    have hi := hf i (Finset.mem_insert_self ..)
    rw [sum_insert hn hi, mul_add_arr _ (by wt), ih,
      sum_insert (f := fun i => g * f i) hn (hg.mul hi)]
    exact fun j hj => hf j (Finset.mem_insert_of_mem hj)

variable [Finite ι]

theorem sumAll_mul (hf : ∀ i, f i :ₒ X ⟶ Y) (hg : g :ₒ V ⟶ W) :
    (X.sumAll Y f) * g = (X * V).sumAll (Y * W) fun i => f i * g :=
  sum_mul_arr (fun i _ => hf i) hg

theorem mul_sumAll (hg : g :ₒ V ⟶ W) (hf : ∀ i, f i :ₒ X ⟶ Y) :
    g * (X.sumAll Y f) = (V * X).sumAll (W * Y) fun i => g * f i :=
  mul_sum_arr hg fun i _ => hf i

end Ob

namespace Stack
variable [Finite ι] [Finite κ]
variable (s s' : C.Stack ι) (t t' : C.Stack κ)
  (X : C.Ob) {Y V W : C.Ob}

/-- Extend a decomposition by tensoring on the right. -/
def tensorRight : C.Stack ι where
  total := s.total * X
  part i := s.part i * X
  inc i := s.inc i * X.id
  pr i := s.pr i * X.id
  inc_on i := by wt
  pr_on i := by wt
  pr_inc i := by rwₒ [← comp_mul_id, pr_inc, id_mul]
  pr_inc_ne h := by
    rwₒ [← comp_mul_id, pr_inc_ne _ h, zero_mul_arr, src_id, tgt_id]
  sum_inc_pr := by
    have h : ∀ i, s.inc i ⊚ s.pr i :ₒ s.total ⟶ s.total := fun _ => by wt
    rw [id_mul, ← s.sum_inc_pr,
        sumAll_mul h (on_self X.id)]
    exact sumAll_congr _ _ fun i => by rwₒ [← comp_mul_id]

@[simp, wt] theorem tensorRight_total : (s.tensorRight X).total = s.total * X := rfl
@[simp, wt] theorem tensorRight_part (i : ι) : (s.tensorRight X).part i = s.part i * X := rfl
@[simp] theorem tensorRight_inc (i : ι) : (s.tensorRight X).inc i = s.inc i * X.id := rfl
@[simp] theorem tensorRight_pr (i : ι) : (s.tensorRight X).pr i = s.pr i * X.id := rfl

theorem tensorRight_lift {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, f i :ₒ Y ⟶ s.part i) (hg : g :ₒ V ⟶ W) :
    ((s.tensorRight W).lift (Y * V) fun i => f i * g) = s.lift Y f * g := by
  refine (s.tensorRight W).pr_ext (lift_on ..) (by wt) fun i => ?_
  rw [pr_lift]
  · rwₒ [tensorRight_pr, ← comp_mul_comp, pr_lift s hf, id_comp hg.tgt]
  · exact fun j => by wt

theorem tensorRight_desc {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ Y) (hg : g :ₒ V ⟶ W) :
    ((s.tensorRight V).desc (Y * W) fun i => f i * g) = s.desc Y f * g := by
  refine (s.tensorRight V).inc_ext (desc_on ..) (by wt) fun i => ?_
  rw [desc_inc]
  · rwₒ [tensorRight_inc, ← comp_mul_comp, desc_inc s hf, comp_id hg.src]
  · exact fun j => by wt

theorem tensorRight_diag {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ s'.part i) (hg : g :ₒ V ⟶ W) :
    ((s.tensorRight V).diag (s'.tensorRight W) fun i => f i * g) = s.diag s' f * g := by
  refine (s.tensorRight V).inc_ext (diag_on ..) (by wt) fun i => ?_
  rw [diag_inc]
  · rwₒ [tensorRight_inc, tensorRight_inc, ← comp_mul_comp, ← comp_mul_comp,
      diag_inc s s' hf, comp_id hg.src, id_comp hg.tgt]
  · exact fun j => by wt

theorem tensorRight_box [C.Rectangle] {U : ι → C.Cut} {T : C.Cut}
    (hu : ∀ i, U i ≤ (s.part i).full) (ht : T ≤ X.full) :
    ((s.tensorRight X).box fun i => U i * T) = s.box U * T := by
  let := Fintype.ofFinite ι
  rw [box_eq, box_eq, finset_sup_mul]
  refine congrArg (Finset.sup Finset.univ) (funext fun i => ?_)
  rw [tensorRight_inc]
  exact map_mul_id (by wt) ht

/-- Extend a decomposition by tensoring on the left. -/
def tensorLeft : C.Stack ι where
  total := X * s.total
  part i := X * s.part i
  inc i := X.id * s.inc i
  pr i := X.id * s.pr i
  inc_on i := by wt
  pr_on i := by wt
  pr_inc i := by rwₒ [← id_mul_comp, pr_inc, id_mul]
  pr_inc_ne h := by
    rwₒ [← id_mul_comp, pr_inc_ne _ h, mul_zero_arr, src_id, tgt_id]
  sum_inc_pr := by
    have h : ∀ i, s.inc i ⊚ s.pr i :ₒ s.total ⟶ s.total := fun _ => by wt
    rw [id_mul, ← s.sum_inc_pr,
        mul_sumAll (on_self X.id) h]
    exact sumAll_congr _ _ fun i => by rwₒ [← id_mul_comp]

@[simp, wt] theorem tensorLeft_total : (s.tensorLeft X).total = X * s.total := rfl
@[simp, wt] theorem tensorLeft_part (i : ι) : (s.tensorLeft X).part i = X * s.part i := rfl
@[simp] theorem tensorLeft_inc (i : ι) : (s.tensorLeft X).inc i = X.id * s.inc i := rfl
@[simp] theorem tensorLeft_pr (i : ι) : (s.tensorLeft X).pr i = X.id * s.pr i := rfl

theorem tensorLeft_lift {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, f i :ₒ Y ⟶ s.part i) (hg : g :ₒ V ⟶ W) :
    ((s.tensorLeft W).lift (V * Y) fun i => g * f i) = g * s.lift Y f := by
  refine (s.tensorLeft W).pr_ext (lift_on ..) (by wt) fun i => ?_
  rw [pr_lift]
  · rwₒ [tensorLeft_pr, ← comp_mul_comp, pr_lift s hf, id_comp hg.tgt]
  · exact fun j => by wt

theorem tensorLeft_desc {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ Y) (hg : g :ₒ V ⟶ W) :
    ((s.tensorLeft V).desc (W * Y) fun i => g * f i) = g * s.desc Y f := by
  refine (s.tensorLeft V).inc_ext (desc_on ..) (by wt) fun i => ?_
  rw [desc_inc]
  · rwₒ [tensorLeft_inc, ← comp_mul_comp, desc_inc s hf, comp_id hg.src]
  · exact fun j => by wt

theorem tensorLeft_diag {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ s'.part i) (hg : g :ₒ V ⟶ W) :
    ((s.tensorLeft V).diag (s'.tensorLeft W) fun i => g * f i) = g * s.diag s' f := by
  refine (s.tensorLeft V).inc_ext (diag_on ..) (by wt) fun i => ?_
  rw [diag_inc]
  · rwₒ [tensorLeft_inc, tensorLeft_inc, ← comp_mul_comp, ← comp_mul_comp,
      diag_inc s s' hf, comp_id hg.src, id_comp hg.tgt]
  · exact fun j => by wt

theorem tensorLeft_box [C.Rectangle] {U : ι → C.Cut} {T : C.Cut}
    (hu : ∀ i, U i ≤ (s.part i).full) (ht : T ≤ X.full) :
    ((s.tensorLeft X).box fun i => T * U i) = T * s.box U := by
  let := Fintype.ofFinite ι
  rw [box_eq, box_eq, mul_finset_sup]
  refine congrArg (Finset.sup Finset.univ) (funext fun i => ?_)
  rw [tensorLeft_inc]
  exact map_id_mul ht (by wt)

/-! Two-sided distribution -/

def copyMaps (s : C.Stack ι) (inc pr : ι → C.Arr)
    (hi : s.inc = inc) (hp : s.pr = pr) : C.Stack ι where
  part := s.part
  total := s.total
  inc := inc
  pr := pr
  inc_on := hi ▸ s.inc_on
  pr_on := hp ▸ s.pr_on
  pr_inc := hi ▸ hp ▸ s.pr_inc
  pr_inc_ne h := hi ▸ hp ▸ s.pr_inc_ne h
  sum_inc_pr := hi ▸ hp ▸ s.sum_inc_pr

/-- Tensor product decomposition. -/
def tensor : C.Stack (ι × κ) :=
  copyMaps
    ((s.tensorRight t.total).prod (fun i => t.tensorLeft (s.part i)) (fun _ => rfl))
    (fun p => s.inc p.1 * t.inc p.2)
    (fun p => s.pr p.1 * t.pr p.2)
    (funext fun p => by
      rwₒ [prod_inc, tensorRight_inc, tensorLeft_inc, ← comp_mul_comp, comp_id, id_comp])
    (funext fun p => by
      rwₒ [prod_pr, tensorLeft_pr, tensorRight_pr, ← comp_mul_comp, id_comp, comp_id])

@[simp, wt] theorem tensor_total : (s.tensor t).total = s.total * t.total := rfl
@[simp, wt] theorem tensor_part (p : ι × κ) :
    (s.tensor t).part p = s.part p.1 * t.part p.2 := rfl
@[simp] theorem tensor_inc (p : ι × κ) :
    (s.tensor t).inc p = s.inc p.1 * t.inc p.2 := rfl
@[simp] theorem tensor_pr (p : ι × κ) :
    (s.tensor t).pr p = s.pr p.1 * t.pr p.2 := rfl

theorem tensor_eq_prod :
    s.tensor t = (s.tensorRight t.total).prod (fun i => t.tensorLeft (s.part i)) (fun _ => rfl) := by
  refine ext_inc _ _ rfl rfl (funext fun p => ?_)
  rwₒ [tensor_inc, prod_inc, tensorRight_inc, tensorLeft_inc,
    ← comp_mul_comp, comp_id, id_comp]

theorem tensor_reindex_comm_eq_prod :
    (s.tensor t).reindex (Equiv.prodComm _ _) =
      (t.tensorLeft s.total).prod (fun j => s.tensorRight (t.part j)) (fun _ => rfl) := by
  refine ext_inc _ _ rfl rfl (funext fun p => ?_)
  simp only [reindex_inc, tensor_inc, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rwₒ [prod_inc, tensorLeft_inc, tensorRight_inc, ← comp_mul_comp, id_comp, comp_id]

variable {f : ι → C.Arr} {g : κ → C.Arr}

theorem tensor_lift
    (hf : ∀ i, f i :ₒ Y ⟶ s.part i) (hg : ∀ j, g j :ₒ V ⟶ t.part j) :
    ((s.tensor t).lift (Y * V) fun p => f p.1 * g p.2) = s.lift Y f * t.lift V g := by
  refine (s.tensor t).pr_ext (lift_on ..) (by wt) fun p => ?_
  rw [pr_lift]
  · rwₒ [tensor_pr, ← comp_mul_comp, pr_lift s hf, pr_lift t hg]
  · exact fun q => by wt

theorem tensor_desc
    (hf : ∀ i, f i :ₒ s.part i ⟶ Y) (hg : ∀ j, g j :ₒ t.part j ⟶ V) :
    ((s.tensor t).desc (Y * V) fun p => f p.1 * g p.2) = s.desc Y f * t.desc V g := by
  refine (s.tensor t).inc_ext (desc_on ..) (by wt) fun p => ?_
  rw [desc_inc]
  · rwₒ [tensor_inc, ← comp_mul_comp, desc_inc s hf, desc_inc t hg]
  · exact fun q => by wt

theorem tensor_diag
    (hf : ∀ i, f i :ₒ s.part i ⟶ s'.part i) (hg : ∀ j, g j :ₒ t.part j ⟶ t'.part j) :
    ((s.tensor t).diag (s'.tensor t') fun p => f p.1 * g p.2) = s.diag s' f * t.diag t' g := by
  refine (s.tensor t).inc_ext (diag_on ..) (by wt) fun p => ?_
  rw [diag_inc]
  · rwₒ [tensor_inc, tensor_inc, ← comp_mul_comp, ← comp_mul_comp,
      diag_inc s s' hf, diag_inc t t' hg]
  · exact fun q => by wt

theorem tensor_box [C.Rectangle] {U : ι → C.Cut} {T : κ → C.Cut}
    (hu : ∀ i, U i ≤ (s.part i).full) (ht : ∀ j, T j ≤ (t.part j).full) :
    ((s.tensor t).box fun p => U p.1 * T p.2) = s.box U * t.box T := by
  rw [tensor_eq_prod, prod_box, ← tensorRight_box s _ hu (t.box_le_full T)]
  apply congrArg (s.tensorRight t.total).box
  funext i
  exact t.tensorLeft_box (s.part i) (U := T) (T := U i) ht (hu i)

/-! Coherence -/

theorem tensorRight_mul (Y : C.Ob) :
    s.tensorRight (X * Y) = (s.tensorRight X).tensorRight Y := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [id_mul, mul_assoc]

theorem tensorLeft_mul (Y : C.Ob) :
    s.tensorLeft (X * Y) = (s.tensorLeft Y).tensorLeft X := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [id_mul, mul_assoc]

theorem tensorRight_one : s.tensorRight 1 = s := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [id_one]

theorem tensorLeft_one : s.tensorLeft 1 = s := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [id_one]

theorem tensorLeft_tensorRight (Y : C.Ob) :
    (s.tensorLeft X).tensorRight Y = (s.tensorRight Y).tensorLeft X := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem tensor_tensorRight :
    (s.tensor t).tensorRight X = s.tensor (t.tensorRight X) := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem tensor_tensorLeft :
    (s.tensor t).tensorLeft X = (s.tensorLeft X).tensor t := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem tensorRight_tensor :
    (s.tensorRight X).tensor t = s.tensor (t.tensorLeft X) := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem tensor_assoc {α : Type*} [Finite α] (u : C.Stack α) :
    (s.tensor t).tensor u = (s.tensor (t.tensor u)).reindex (Equiv.prodAssoc _ _ _) := by
  refine ext_inc _ _ (funext fun i => ?_) ?_ (funext fun i => ?_) <;> simp [mul_assoc]

theorem diag_swap_right :
    ((s.tensorRight X).diag (s.tensorLeft X) fun i => (s.part i).swap X) =
      s.total.swap X := by
  refine (s.tensorRight X).inc_ext (diag_on ..) (by wt) fun i => ?_
  rw [diag_inc]
  · exact (Ob.swap_nat_on (s.inc_on i) (on_self X.id)).symm
  · exact fun j => by wt

theorem diag_swap_left :
    ((s.tensorLeft X).diag (s.tensorRight X) fun i => X.swap (s.part i)) =
      X.swap s.total := by
  refine (s.tensorLeft X).inc_ext (diag_on ..) (by wt) fun i => ?_
  rw [diag_inc]
  · exact (Ob.swap_nat_on (on_self X.id) (s.inc_on i)).symm
  · exact fun j => by wt

theorem diag_swap :
    ((s.tensor t).diag ((t.tensor s).reindex (Equiv.prodComm _ _))
      fun p => (s.part p.1).swap (t.part p.2)) = s.total.swap t.total := by
  refine (s.tensor t).inc_ext (diag_on ..) (by simp) fun p => ?_
  rw [diag_inc]
  · simp only [reindex_inc, tensor_inc, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact (Ob.swap_nat_on (s.inc_on p.1) (t.inc_on p.2)).symm
  · simp

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
