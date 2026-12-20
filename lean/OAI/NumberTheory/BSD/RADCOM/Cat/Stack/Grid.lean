module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sigma

/-! Coarsening and transposing decompositions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical

open Ob Arr Cut
namespace Stack
variable [Finite ι]

section
variable {J : ι → Type*} [∀ i, Finite (J i)]
  (r : C.Stack (Σ i, J i)) (t : ∀ i, C.Stack (J i))

/-- Group a sigma-indexed stack into a stack of prescribed row totals. -/
def groupSigma (h : ∀ i j, r.part ⟨i,j⟩ = (t i).part j) : C.Stack ι :=
  let s := stack (fun i => (t i).total)
  let b := s.sigma t (fun _ => rfl)
  s.push r.total (b.compare r) (b.compare_on r) (b.iso_compare r
    (funext fun p => (h p.1 p.2).symm))

variable (h : ∀ i j, r.part ⟨i,j⟩ = (t i).part j)

@[simp, wt] theorem groupSigma_total : (r.groupSigma t h).total = r.total := rfl
@[simp, wt] theorem groupSigma_part (i : ι) : (r.groupSigma t h).part i = (t i).total := rfl

theorem groupSigma_inc_inc (i : ι) (j : J i) :
    (r.groupSigma t h).inc i ⊚ (t i).inc j = r.inc ⟨i,j⟩ := by
  rw [groupSigma, push_inc, comp_assoc]
  let b := (stack (fun i => (t i).total)).sigma t (fun _ => rfl)
  exact b.compare_inc r (funext fun p => (h p.1 p.2).symm) ⟨i,j⟩

theorem sigma_groupSigma :
    (r.groupSigma t h).sigma t (fun _ => rfl) = r :=
  ext_inc _ _ (funext fun p => (h p.1 p.2).symm) rfl
    (funext fun p => r.groupSigma_inc_inc t h p.1 p.2)

theorem groupSigma_pr_pr (i : ι) (j : J i) :
    (t i).pr j ⊚ (r.groupSigma t h).pr i = r.pr ⟨i,j⟩ := by
  simpa only [sigma_pr] using
    congrArg (fun s => s.pr ⟨i,j⟩) (r.sigma_groupSigma t h)

theorem groupSigma_inc (i : ι) :
    (r.groupSigma t h).inc i = (t i).desc r.total fun j => r.inc ⟨i,j⟩ := by
  rw [← funext (r.groupSigma_inc_inc t h i), desc_comp_inc]
  exact (r.groupSigma t h).inc_on i

theorem groupSigma_pr (i : ι) :
    (r.groupSigma t h).pr i = (t i).lift r.total fun j => r.pr ⟨i,j⟩ := by
  rw [← funext (r.groupSigma_pr_pr t h i), lift_pr_comp]
  exact (r.groupSigma t h).pr_on i

theorem groupSigma_box (U : (Σ i, J i) → C.Cut) :
    ((r.groupSigma t h).box fun i => (t i).box fun j => U ⟨i,j⟩) = r.box U := by
  simpa only [sigma_groupSigma] using ((r.groupSigma t h).sigma_box t (fun _ => rfl) U).symm

theorem groupSigma_sigma (s : C.Stack ι) (hs : ∀ i, s.part i = (t i).total) :
    (s.sigma t hs).groupSigma t (fun _ _ => rfl) = s :=
  sigma_ext _ t (fun _ => rfl) hs (sigma_groupSigma ..)

end

section
variable [Finite κ]
  (r : C.Stack (ι × κ)) (t : ι → C.Stack κ)

/-- Group a prod-indexed stack into a stack of prescribed row totals. -/
def groupProd (h : ∀ i j, r.part ⟨i,j⟩ = (t i).part j) : C.Stack ι :=
  let s := stack (fun i => (t i).total)
  let b := s.prod t (fun _ => rfl)
  s.push r.total (b.compare r) (b.compare_on r) (b.iso_compare r
    (funext fun p => (h p.1 p.2).symm))

variable (h : ∀ i j, r.part ⟨i,j⟩ = (t i).part j)

@[simp, wt] theorem groupProd_total : (r.groupProd t h).total = r.total := rfl
@[simp, wt] theorem groupProd_part (i : ι) : (r.groupProd t h).part i = (t i).total := rfl

theorem groupProd_inc_inc (i : ι) (j : κ) :
    (r.groupProd t h).inc i ⊚ (t i).inc j = r.inc ⟨i,j⟩ := by
  rw [groupProd, push_inc, comp_assoc]
  let b := (stack (fun i => (t i).total)).prod t (fun _ => rfl)
  exact b.compare_inc r (funext fun p => (h p.1 p.2).symm) ⟨i,j⟩

theorem prod_groupProd :
    (r.groupProd t h).prod t (fun _ => rfl) = r :=
  ext_inc _ _ (funext fun p => (h p.1 p.2).symm) rfl
    (funext fun p => r.groupProd_inc_inc t h p.1 p.2)

theorem groupProd_pr_pr (i : ι) (j : κ) :
    (t i).pr j ⊚ (r.groupProd t h).pr i = r.pr ⟨i,j⟩ := by
  simpa only [prod_pr] using
    congrArg (fun s => s.pr ⟨i,j⟩) (r.prod_groupProd t h)

theorem groupProd_inc (i : ι) :
    (r.groupProd t h).inc i = (t i).desc r.total fun j => r.inc ⟨i,j⟩ := by
  rw [← funext (r.groupProd_inc_inc t h i), desc_comp_inc]
  exact (r.groupProd t h).inc_on i

theorem groupProd_pr (i : ι) :
    (r.groupProd t h).pr i = (t i).lift r.total fun j => r.pr ⟨i,j⟩ := by
  rw [← funext (r.groupProd_pr_pr t h i), lift_pr_comp]
  exact (r.groupProd t h).pr_on i

theorem groupProd_box (U : (ι × κ) → C.Cut) :
    ((r.groupProd t h).box fun i => (t i).box fun j => U ⟨i,j⟩) = r.box U := by
  simpa only [prod_groupProd] using ((r.groupProd t h).prod_box t (fun _ => rfl) U).symm

theorem groupProd_prod (s : C.Stack ι) (hs : ∀ i, s.part i = (t i).total) :
    (s.prod t hs).groupProd t (fun _ _ => rfl) = s :=
  prod_ext _ t (fun _ => rfl) hs (prod_groupProd ..)

end

section
variable [Finite κ]

/-- Rows `r` further decompose the parts of `s` to form a grid. Given corresponding
column decompositions `c`, decompose the total over columns instead of rows. -/
def transp (s : C.Stack ι) (r : ι → C.Stack κ) (c : κ → C.Stack ι)
    (hr : ∀ i, s.part i = (r i).total)
    (h : ∀ i j, (r i).part j = (c j).part i) : C.Stack κ :=
  ((s.prod r hr).reindex (Equiv.prodComm _ _)).groupProd c fun j i => h i j

variable (s : C.Stack ι) (r : ι → C.Stack κ) (c : κ → C.Stack ι)
    (hr : ∀ i, s.part i = (r i).total)
    (h : ∀ i j, (r i).part j = (c j).part i)

@[simp, wt] theorem transp_total : (s.transp r c hr h).total = s.total := rfl
@[simp, wt] theorem transp_part (j : κ) : (s.transp r c hr h).part j = (c j).total := rfl

theorem prod_transp :
    (s.transp r c hr h).prod c (fun _ => rfl) =
      (s.prod r hr).reindex (Equiv.prodComm _ _) := by
  unfold transp
  rw [prod_groupProd]

theorem transp_inc_inc (i : ι) (j : κ) :
    (s.transp r c hr h).inc j ⊚ (c j).inc i = s.inc i ⊚ (r i).inc j := by
  rw [transp, groupProd_inc_inc]; rfl

theorem transp_pr_pr (i : ι) (j : κ) :
    (c j).pr i ⊚ (s.transp r c hr h).pr j = (r i).pr j ⊚ s.pr i := by
  rw [transp, groupProd_pr_pr]; rfl

theorem pr_inc_transp (i : ι) (j : κ) :
    s.pr i ⊚ (s.transp r c hr h).inc j = (r i).inc j ⊚ (c j).pr i := by
  refine (c j).inc_ext (X := s.part i) (by wt) (by wt) fun k => ?_
  rw [comp_assoc, transp_inc_inc, ← comp_assoc, comp_assoc ((r i).inc j)]
  by_cases e : i = k
  · subst k; rwₒ [pr_inc, id_comp, pr_inc, comp_id]
  · rw [pr_inc_ne _ e, pr_inc_ne _ e, zero_comp, comp_zero, src_inc, tgt_inc, hr i, h k j]

theorem transp_pr_inc (i : ι) (j : κ) :
    (s.transp r c hr h).pr j ⊚ s.inc i = (c j).inc i ⊚ (r i).pr j := by
  refine (r i).inc_ext (X := (c j).total) (by wt) (by wt) fun k => ?_
  rw [comp_assoc, ← transp_inc_inc s r c hr h, ← comp_assoc, comp_assoc ((c j).inc i)]
  by_cases e : j = k
  · subst k; rwₒ [pr_inc, id_comp, pr_inc, comp_id]
  · rw [pr_inc_ne _ e, pr_inc_ne _ e, zero_comp, comp_zero, src_inc, tgt_inc,
      transp_part, h i k]

theorem transp_transp :
    (s.transp r c hr h).transp c r (fun _ => rfl) (fun j i => (h i j).symm) = s := by
  refine prod_ext _ r (fun _ => rfl) hr ?_
  rw [prod_transp, prod_transp]; rfl

theorem transp_box (U : ι → κ → C.Cut) :
    ((s.transp r c hr h).box fun j => (c j).box fun i => U i j) =
      s.box fun i => (r i).box fun j => U i j := by
  have q := (s.prod r hr).reindex_box (Equiv.prodComm _ _) (fun p => U p.1 p.2)
  rw [← prod_transp s r c hr h, prod_box, prod_box] at q
  exact q

theorem transp_pack (x : ι → κ → C.El) :
    ((s.transp r c hr h).pack fun j => (c j).pack fun i => x i j) =
      s.pack fun i => (r i).pack fun j => x i j := by
  have q := (s.prod r hr).reindex_pack (Equiv.prodComm _ _) (fun p => x p.1 p.2)
  rw [← prod_transp s r c hr h, prod_pack, prod_pack] at q
  exact q

theorem transp_diag
    (s' : C.Stack ι) (r' : ι → C.Stack κ) (c' : κ → C.Stack ι)
    (hr' : ∀ i, s'.part i = (r' i).total)
    (h' : ∀ i j, (r' i).part j = (c' j).part i)
    (f : ι → κ → C.Arr) :
    ((s.transp r c hr h).diag (s'.transp r' c' hr' h')
      fun j => (c j).diag (c' j) fun i => f i j) =
    s.diag s' fun i => (r i).diag (r' i) fun j => f i j := by
  have q := (s.prod r hr).reindex_diag (s'.prod r' hr') (Equiv.prodComm _ _)
    (fun p => f p.1 p.2)
  rw [← prod_transp s r c hr h, ← prod_transp s' r' c' hr' h', prod_diag, prod_diag] at q
  exact q

end

/-! Pointwise sum -/

section
variable (s t : C.Stack ι)

/-- Pointwise binary direct sum of decompositions. -/
def pointPlus : C.Stack ι where
  part i := s.part i ⊞ t.part i
  total := s.total ⊞ t.total
  inc i := s.inc i ⊞ t.inc i
  pr i := s.pr i ⊞ t.pr i
  inc_on _ := by wt
  pr_on _ := by wt
  pr_inc i := by rwₒ [plus_comp_plus, pr_inc, pr_inc, id_plus_id]
  pr_inc_ne h := by rwₒ [plus_comp_plus, pr_inc_ne _ h, pr_inc_ne _ h, zero_plus_zero]
  sum_inc_pr := by
    let := Fintype.ofFinite ι
    refine Arr.ext rfl rfl fun x => ?_
    apply Ob.plus_ext (X := s.total) (Y := t.total) (by wt) (by wt)
    · rw [sumAll_apply, map_sum]
      · simp [sum_inc_pr_apply]
      exact fun i => by wt
    · rw [sumAll_apply, map_sum]
      · simp [sum_inc_pr_apply]
      exact fun i => by wt

@[simp, wt] theorem pointPlus_total : (s.pointPlus t).total = s.total ⊞ t.total := rfl
@[simp, wt] theorem pointPlus_part (i : ι) :
    (s.pointPlus t).part i = s.part i ⊞ t.part i := rfl
@[simp] theorem pointPlus_inc (i : ι) :
    (s.pointPlus t).inc i = s.inc i ⊞ t.inc i := rfl
@[simp] theorem pointPlus_pr (i : ι) :
    (s.pointPlus t).pr i = s.pr i ⊞ t.pr i := rfl

theorem pointPlus_box (U V : ι → C.Cut) :
    ((s.pointPlus t).box fun i => (s.part i).box (t.part i) (U i) (V i)) =
      s.total.box t.total (s.box U) (t.box V) := by
  ext x
  simp only [Stack.mem_box, Ob.mem_box, pointPlus_total, pointPlus_pr]
  have h (i : ι) : (s.pr i ⊞ t.pr i) x ∈ (s.part i ⊞ t.part i).full := by wt
  have h₁ : s.total.fst t.total x ∈ s.total.full := by wt
  have h₂ : s.total.snd t.total x ∈ t.total.full := by wt
  simp [h, h₁, h₂, forall_and]

theorem pointPlus_pack (x y : ι → C.El) :
    ((s.pointPlus t).pack fun i => (s.part i).zip (t.part i) (x i) (y i)) =
      s.total.zip t.total (s.pack x) (t.pack y) := by
  refine (s.pointPlus t).el_ext (pack_mem ..) (by wt) fun i => ?_
  rw [pr_pack]
  simp

theorem pointPlus_diag (s' t' : C.Stack ι) {f g : ι → C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ s'.part i)
    (hg : ∀ i, g i :ₒ t.part i ⟶ t'.part i) :
    ((s.pointPlus t).diag (s'.pointPlus t') fun i => f i ⊞ g i) =
      s.diag s' f ⊞ t.diag t' g := by
  refine (s.pointPlus t).inc_ext (diag_on ..) (by wt) fun i => ?_
  rw [diag_inc]
  · rwₒ [pointPlus_inc, pointPlus_inc, plus_comp_plus, plus_comp_plus,
      diag_inc s s' hf, diag_inc t t' hg]
  exact fun i => by wt

end

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
