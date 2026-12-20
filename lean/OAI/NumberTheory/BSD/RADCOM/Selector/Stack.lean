module
public import OAI.NumberTheory.BSD.RADCOM.Selector.StackDefs
public import OAI.NumberTheory.BSD.RADCOM.Selector.Sheet
public import OAI.NumberTheory.BSD.RADCOM.Selector.Glue
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Stack

/-!
Selectors and stacks.

* `s.diagSelector P`: direct sum of selectors.
* `s.selector`: selector by parts; `s.selector.Stable Z` iff Z is a box.
* `P.stack`: split a finite selector in a regular sheet.
* `P.cols ι`: column amplification.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr
open scoped Classical

variable {C : Sheet} {X Y : C.Ob} {α β ι : Type*} [Finite ι]

namespace Selector

variable (R : Type*) [Ring R] (a : α)

theorem commutes_atPoint (x : R) : (atPoint R a).Commutes x := by
  intro e
  rw [atPoint_event]
  split <;> simp

theorem map_atPoint (f : α → β) : (atPoint R a).map f = atPoint R (f a) := by
  refine ext (fun e => ?_)
  by_cases h : f a ∈ e <;> simp [map_event, atPoint_event, h]

variable (X) in
theorem cut_atPoint (e : Set α) [Decidable (a ∈ e)] :
    (atPoint X.End a).cut e = if a ∈ e then X.full else ⊥ := by
  by_cases h : a ∈ e <;> simp [cut,atPoint_event,h]

theorem stable_atPoint {Z : C.Cut} (hz : Z ≤ X.full) :
    (atPoint X.End a).Stable Z :=
  (atPoint X.End a).stable_of_le_singleton (a := a) (by simpa [cut_atPoint])

theorem intertwines_atPoint {f : C.Arr} (hf : f :ₒ X ⟶ Y) :
    (atPoint X.End a).Intertwines (atPoint Y.End a) f where

  on := hf
  comm e := by
    obtain ⟨rfl,rfl⟩ := hf
    by_cases h : a ∈ e <;> simp [atPoint_event,h]

end Selector

namespace Sheet.Stack

variable (s t : C.Stack ι)

section Diag

variable (P : ∀ i, Selector (s.part i).End α)

theorem diagSelector_event (e) :
    s.diagSelector P e = s.diagEnd (fun i => P i e) := rfl

theorem arr_diagSelector (e) :
    (s.diagSelector P e).arr = s.diag s (fun i => (P i e).arr) := rfl

theorem cut_diagSelector (e) :
    (s.diagSelector P).cut e = s.box (fun i => (P i).cut e) :=
  s.im_diag s (fun i => (P i e).on)

theorem map_diagSelector (f : α → β) :
    (s.diagSelector P).map f = s.diagSelector (fun i => (P i).map f) := rfl

theorem intertwines_inc (i) : (P i).Intertwines (s.diagSelector P) (s.inc i) where
  on := s.inc_on i
  comm e := (s.diag_inc s (fun i => (P i e).on) i).symm

theorem intertwines_pr (i) : (s.diagSelector P).Intertwines (P i) (s.pr i) where
  on := s.pr_on i
  comm e := s.pr_diag s (fun i => (P i e).on) i

theorem stable_diagSelector_box {U : ι → C.Cut} (h : ∀ i, (P i).Stable (U i)) :
    (s.diagSelector P).Stable (s.box U) where
  le_full := s.box_le_full _
  map_le e := by
    rw [arr_diagSelector, s.map_diag_box s (fun i => (P i e).on)]
    exact s.box_mono (fun i => (h i).map_le _)

theorem glue_diagSelector_box [Finite α] (U : α → ι → C.Cut) :
    (s.diagSelector P).glue (fun a => s.box (U a)) =
      s.box (fun i => (P i).glue (fun a => U a i)) := by
  let := Fintype.ofFinite α
  simp only [Selector.glue_eq, arr_diagSelector]
  rw [box_finset_sup]
  exact Finset.sup_congr rfl (fun a _ => s.map_diag_box s (fun i => (P i {a}).on) _)

variable {P} {Q : ∀ i, Selector (t.part i).End α} {R : Selector X.End α}

theorem intertwines_diag {f : ι → C.Arr}
    (h : ∀ i, (P i).Intertwines (Q i) (f i)) :
    (s.diagSelector P).Intertwines (t.diagSelector Q) (s.diag t f) := by
  refine (Selector.intertwines_iff _ _ (s.diag_on t f)).mpr (fun e => ?_)
  rw [cut_diagSelector, cut_diagSelector, s.map_diag_box t (fun i => (h i).on)]
  exact t.box_mono (fun i => (h i).map_cut_le _)

theorem intertwines_desc {f : ι → C.Arr} (h : ∀ i, (P i).Intertwines R (f i)) :
    (s.diagSelector P).Intertwines R (s.desc X f) := by
  refine (Selector.intertwines_iff _ _ (s.desc_on X f)).mpr (fun e => ?_)
  rw [cut_diagSelector, s.map_desc_box_le_iff (fun i => (h i).on)]
  exact fun i => (h i).map_cut_le _

theorem intertwines_lift {f : ι → C.Arr} (h : ∀ i, R.Intertwines (P i) (f i)) :
    R.Intertwines (s.diagSelector P) (s.lift X f) := by
  refine (Selector.intertwines_iff _ _ (s.lift_on X f)).mpr (fun e => ?_)
  rw [cut_diagSelector, s.map_lift_le_box_iff (fun i => (h i).on)]
  exact fun i => (h i).map_cut_le _

theorem intertwines_mat {κ : Type*} [Finite κ] (t : C.Stack κ)
    {Q : ∀ j, Selector (t.part j).End α} {f : κ → ι → C.Arr}
    (h : ∀ j i, (P i).Intertwines (Q j) (f j i)) :
    (s.diagSelector P).Intertwines (t.diagSelector Q) (s.mat t f) :=
  t.intertwines_lift (fun j => s.intertwines_desc (h j))

end Diag

section Selector

theorem arr_selector (e : Set ι) [DecidablePred (· ∈ e)] :
    (s.selector e).arr = s.diag s (fun i =>
      if i ∈ e then (s.part i).id else (s.part i).zero (s.part i)) := by
  rw [selector,arr_diagSelector]
  refine congrArg _ (funext fun i => ?_)
  by_cases h : i ∈ e <;> simp [Selector.atPoint_event,h]

theorem cut_selector (e : Set ι) [DecidablePred (· ∈ e)] :
    s.selector.cut e = s.box (fun i => if i ∈ e then (s.part i).full else ⊥) := by
  rw [selector,cut_diagSelector]
  exact congrArg _ (funext fun i => Selector.cut_atPoint _ i e)

theorem map_selector (f : ι → α) :
    s.selector.map f = s.diagSelector (fun i => .atPoint _ (f i)) := by
  rw [selector,map_diagSelector]
  simp only [Selector.map_atPoint]

theorem intertwines_inc_selector (i) :
    (Selector.atPoint (s.part i).End i).Intertwines s.selector (s.inc i) :=
  s.intertwines_inc (fun i => .atPoint _ i) i

theorem intertwines_pr_selector (i) :
    s.selector.Intertwines (.atPoint (s.part i).End i) (s.pr i) :=
  s.intertwines_pr (fun i => .atPoint _ i) i

theorem selector_inc (i) (e : Set ι) [Decidable (i ∈ e)] :
    (s.selector e).arr ⊚ s.inc i =
      if i ∈ e then s.inc i else (s.part i).zero s.total := by
  rw [← (s.intertwines_inc_selector i).comm, Selector.atPoint_event]
  split
  · exact comp_id (s.src_inc i)
  · simp

theorem pr_selector (i) (e : Set ι) [Decidable (i ∈ e)] :
    s.pr i ⊚ (s.selector e).arr =
      if i ∈ e then s.pr i else s.total.zero (s.part i) := by
  rw [(s.intertwines_pr_selector i).comm, Selector.atPoint_event]
  split
  · exact id_comp (s.tgt_pr i)
  · simp

theorem arr_selector_singleton (i) :
    (s.selector {i}).arr = s.inc i ⊚ s.pr i := by
  refine s.inc_ext (Ob.Hom.on _) ((s.inc_on i).comp (s.pr_on i)) (fun j => ?_)
  rw [selector_inc, comp_assoc]
  by_cases h : i = j
  · subst j; rw [pr_inc, comp_id (s.src_inc i), ite_eq_left (Set.mem_singleton i)]
  · rw [pr_inc_ne _ h]; simp [Ne.symm h]

theorem cut_selector_singleton (i) : s.selector.cut {i} = (s.inc i).im := by
  rw [Selector.cut, arr_selector_singleton, im_comp, (s.epi_pr i).im, tgt_pr,
      map_full (s.src_inc i)]

theorem glue_selector (U : ι → C.Cut) :
    s.selector.glue U = s.box (fun i => (s.pr i).map (U i)) :=
  eq_of_forall_ge_iff fun _ => by
    rw [Selector.glue_le_iff, box_le_iff]
    simp only [arr_selector_singleton, map_comp]

theorem stable_selector_box (U : ι → C.Cut) : s.selector.Stable (s.box U) := by
  rw [← box_inf_full, selector]
  exact s.stable_diagSelector_box _ (fun i => Selector.stable_atPoint i inf_le_right)

theorem stable_selector_iff (Z : C.Cut) :
    s.selector.Stable Z ↔ s.box (fun i => (s.pr i).map Z) = Z := by
  constructor
  · intro h
    simpa only [glue_selector] using h.glue_const
  · intro h
    rw [← h]
    exact s.stable_selector_box _

theorem intertwines_diag_selector {f : ι → C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    s.selector.Intertwines t.selector (s.diag t f) :=
  s.intertwines_diag t (P := fun i => .atPoint _ i) (Q := fun i => .atPoint _ i)
    (fun i => Selector.intertwines_atPoint i (hf i))

theorem commutes_selector_diagEnd (a : ∀ i, (s.part i).End) :
    s.selector.Commutes (s.diagEnd a) :=
  (s.selector.commutes_iff_intertwines _).mpr (s.intertwines_diag_selector s (fun i => (a i).on))

theorem diag_of_intertwines {f : C.Arr} (h : s.selector.Intertwines t.selector f) :
    s.diag t (fun i => t.pr i ⊚ f ⊚ s.inc i) = f := by
  refine s.inc_ext (s.diag_on ..) h.on (fun i => ?_)
  rw [diag_inc, ← comp_assoc, ← t.arr_selector_singleton, ← comp_assoc, ← h.comm,
      comp_assoc, selector_inc, ite_eq_left (Set.mem_singleton i)]
  exact fun j => (t.pr_on j).comp (h.on.comp (s.inc_on j))

theorem commutes_selector_iff (a : s.total.End) :
    s.selector.Commutes a ↔ a ∈ Set.range s.diagEnd := by
  constructor
  · intro h
    refine ⟨fun i => ⟨_,(s.pr_on i).comp (a.on.comp (s.inc_on i))⟩, Ob.Hom.ext ?_⟩
    exact s.diag_of_intertwines s ((s.selector.commutes_iff_intertwines _).mp h)
  · rintro ⟨_,rfl⟩; exact s.commutes_selector_diagEnd _

end Selector

end Sheet.Stack

namespace Selector

section Split

theorem ext_cut_finite [Finite α] {P Q : Selector X.End α}
    (h : ∀ i, P.cut {i} ≤ Q.cut {i}) : P = Q := by
  apply ext_cut
  intro e
  rw [← e.toFinite.coe_toFinset, P.cut_finset, Q.cut_finset]
  exact Finset.sup_mono_fun (fun i _ => h i)

variable [C.Reg] (P : Selector X.End ι)

/-- Split the selector into a stack by taking subobjects. -/
def stack : C.Stack ι :=
  let := Fintype.ofFinite ι
  P.direct.stack

@[simp] theorem stack_total : P.stack.total = X := rfl
@[simp] theorem stack_part (i) : P.stack.part i = X.sub (P.cut {i}) := rfl

theorem stack_inc (i) : P.stack.inc i = X.incl (P.cut {i}) := by
  let := Fintype.ofFinite ι
  exact P.direct.stack_inc _

@[simp] theorem stack_inc_im (i) : (P.stack.inc i).im = P.cut {i} := by
  let := Fintype.ofFinite ι
  exact P.direct.stack_inc_im _

theorem selector_stack : P.stack.selector = P :=
  ext_cut_finite fun i => by rw [Stack.cut_selector_singleton, stack_inc_im]

theorem stack_inc_pr (i) : P.stack.inc i ⊚ P.stack.pr i = (P {i}).arr := by
  rw [← Stack.arr_selector_singleton]
  exact congrArg (fun p : Selector X.End ι => (p {i}).arr) P.selector_stack

theorem glue_eq_box (U : ι → C.Cut) :
    P.glue U = P.stack.box (fun i => (P.stack.pr i).map (U i)) :=
  (congrArg (fun p : Selector X.End ι => p.glue U) P.selector_stack.symm).trans
    (P.stack.glue_selector U)

theorem stable_iff_box (Z : C.Cut) :
    P.Stable Z ↔ P.stack.box (fun i => (P.stack.pr i).map Z) = Z :=
  (iff_of_eq (congrArg (fun p : Selector X.End ι => p.Stable Z)
    P.selector_stack.symm)).trans (P.stack.stable_selector_iff Z)

end Split

variable (P : Selector X.End α) (ι)

theorem cols_eq : P.cols ι = (X.colsStack ι).diagSelector (fun _ => P) := rfl

theorem cols_event (e) : P.cols ι e = (P e).cols ι := rfl

theorem arr_cols (e) : (P.cols ι e).arr = X.colsMap X ι (P e).arr := rfl

theorem cut_cols (e) :
    (P.cols ι).cut e = (X.colsStack ι).box (fun _ => P.cut e) :=
  (X.colsStack ι).cut_diagSelector (fun _ => P) e

theorem map_cols (f : α → β) : (P.cols ι).map f = (P.map f).cols ι := rfl

theorem intertwines_inc_cols (i) :
    P.Intertwines (P.cols ι) ((X.colsStack ι).inc i) :=
  (X.colsStack ι).intertwines_inc (fun _ => P) i

theorem intertwines_pr_cols (i) :
    (P.cols ι).Intertwines P ((X.colsStack ι).pr i) :=
  (X.colsStack ι).intertwines_pr (fun _ => P) i

theorem stable_cols_box {U : ι → C.Cut} (h : ∀ i, P.Stable (U i)) :
    (P.cols ι).Stable ((X.colsStack ι).box U) :=
  (X.colsStack ι).stable_diagSelector_box (fun _ => P) h

variable {κ : Type*} [Finite κ] {ι}

theorem intertwines_opMat {M : Matrix κ ι X.End}
    (h : ∀ j i, P.Commutes (M j i)) :
    (P.cols ι).Intertwines (P.cols κ) (X.opMat M) :=
  (X.colsStack ι).intertwines_mat (X.colsStack κ) (P := fun _ => P) (Q := fun _ => P)
    (fun j i => (P.commutes_iff_intertwines _).mp (h j i))

theorem intertwines_opRow {r : ι → X.End} (h : ∀ i, P.Commutes (r i)) :
    (P.cols ι).Intertwines P (X.opRow r) :=
  (X.colsStack ι).intertwines_desc (P := fun _ => P)
    (fun i => (P.commutes_iff_intertwines _).mp (h i))

theorem intertwines_opCol {r : ι → X.End} (h : ∀ i, P.Commutes (r i)) :
    P.Intertwines (P.cols ι) (X.opCol r) :=
  (X.colsStack ι).intertwines_lift (P := fun _ => P)
    (fun i => (P.commutes_iff_intertwines _).mp (h i))

variable {K : Type*} [Field K] [C.Linear K]

theorem commutes_sca (c : K) : P.Commutes (algebraMap K _ c) :=
  fun e => (Algebra.commutes c (P e)).symm

theorem intertwines_mtrx (M : Matrix κ ι K) :
    (P.cols ι).Intertwines (P.cols κ) (X.mtrx M) :=
  P.intertwines_opMat (M := M.map (algebraMap K _)) (fun j i => P.commutes_sca (M j i))

theorem intertwines_row (f : ι → K) : (P.cols ι).Intertwines P (X.row f) :=
  P.intertwines_opRow (r := fun i => algebraMap K _ (f i)) (fun i => P.commutes_sca (f i))

theorem intertwines_col (f : ι → K) : P.Intertwines (P.cols ι) (X.col f) :=
  P.intertwines_opCol (r := fun i => algebraMap K _ (f i)) (fun i => P.commutes_sca (f i))

variable {P} (ι)

theorem Intertwines.colsMap {Q : Selector Y.End α} {f : C.Arr}
    (h : P.Intertwines Q f) :
    (P.cols ι).Intertwines (Q.cols ι) (X.colsMap Y ι f) :=
  (X.colsStack ι).intertwines_diag (Y.colsStack ι) (P := fun _ => P) (Q := fun _ => Q)
    (fun _ => h)

theorem Commutes.cols {a : X.End} (h : P.Commutes a) :
    (P.cols ι).Commutes (a.cols ι) :=
  ((P.cols ι).commutes_iff_intertwines _).mpr
    (((P.commutes_iff_intertwines _).mp h).colsMap ι)

end Selector
end OAI.NumberTheory.BSD.RADCOM
