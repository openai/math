module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box

/-! Basic API for selecting coordinates. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

open Arr

variable {C : Sheet} (W : C.Ob) {ι κ η : Type*} [Finite ι] [Finite κ] [Finite η]
variable (f : ι → κ) (g : κ → η)

@[simp] theorem pr_sel (i : ι) :
    (W.colsStack ι).pr i ⊚ W.sel f = (W.colsStack κ).pr (f i) :=
  (W.colsStack ι).pr_lift (f := fun i => (W.colsStack κ).pr (f i))
    (fun i => (W.colsStack κ).pr_on (f i)) i

@[simp] theorem scatter_inc (i : ι) :
    W.scatter f ⊚ (W.colsStack ι).inc i = (W.colsStack κ).inc (f i) :=
  (W.colsStack ι).desc_inc (f := fun i => (W.colsStack κ).inc (f i))
    (fun i => (W.colsStack κ).inc_on (f i)) i

@[simp] theorem pr_sel_apply (i : ι) (x : C.El) :
    (W.colsStack ι).pr i (W.sel f x) = (W.colsStack κ).pr (f i) x :=
  congr_apply (W.pr_sel f i) x

@[simp] theorem scatter_inc_apply (i : ι) (x : C.El) :
    W.scatter f ((W.colsStack ι).inc i x) = (W.colsStack κ).inc (f i) x :=
  congr_apply (W.scatter_inc f i) x

theorem pr_sel_assoc (i : ι) (a : C.Arr) :
    (W.colsStack ι).pr i ⊚ W.sel f ⊚ a = (W.colsStack κ).pr (f i) ⊚ a := by
  rw [← comp_assoc, pr_sel]

theorem scatter_inc_assoc (i : ι) (a : C.Arr) :
    W.scatter f ⊚ (W.colsStack ι).inc i ⊚ a = (W.colsStack κ).inc (f i) ⊚ a := by
  rw [← comp_assoc, scatter_inc]

@[simp] theorem sel_id : W.sel (_root_.id : ι → ι) = (W.cols ι).id :=
  (W.colsStack ι).lift_pr

@[simp] theorem scatter_id : W.scatter (_root_.id : ι → ι) = (W.cols ι).id :=
  (W.colsStack ι).desc_inc_id

theorem sel_comp_sel : W.sel f ⊚ W.sel g = W.sel (g ∘ f) := by
  refine (W.colsStack ι).pr_ext ((W.sel_on f).comp (W.sel_on g)) (W.sel_on _) fun i => ?_
  rw [pr_sel_assoc, pr_sel, pr_sel]
  rfl

theorem scatter_comp_scatter : W.scatter g ⊚ W.scatter f = W.scatter (g ∘ f) := by
  refine (W.colsStack ι).inc_ext ((W.scatter_on g).comp (W.scatter_on f)) (W.scatter_on _) fun i => ?_
  rw [comp_assoc, scatter_inc, scatter_inc, scatter_inc]
  rfl

@[simp] theorem sel_pack (x : κ → C.El) :
    W.sel f ((W.colsStack κ).pack x) = (W.colsStack ι).pack (fun i => x (f i)) := by
  refine (W.colsStack ι).el_ext ((W.sel_on f).apply_mem _) ((W.colsStack ι).pack_mem _)
    (fun i => ?_)
  simp

theorem sel_lift (X : C.Ob) (a : κ → C.Arr) :
    W.sel f ⊚ (W.colsStack κ).lift X a = (W.colsStack ι).lift X (fun i => a (f i)) := by
  refine (W.colsStack ι).pr_ext ((W.sel_on f).comp ((W.colsStack κ).lift_on X a))
    ((W.colsStack ι).lift_on X _) (fun i => ?_)
  rw [pr_sel_assoc, Stack.pr_lift', Stack.pr_lift']
  rfl

theorem desc_scatter (X : C.Ob) (a : κ → C.Arr) :
    (W.colsStack κ).desc X a ⊚ W.scatter f = (W.colsStack ι).desc X (fun i => a (f i)) := by
  refine (W.colsStack ι).inc_ext (((W.colsStack κ).desc_on X a).comp (W.scatter_on f))
    ((W.colsStack ι).desc_on X _) (fun i => ?_)
  rw [comp_assoc, scatter_inc, Stack.desc_inc', Stack.desc_inc']
  rfl

theorem sel_diag (X : C.Ob) (a : κ → C.Arr) :
    W.sel f ⊚ (X.colsStack κ).diag (W.colsStack κ) a
    = (X.colsStack ι).diag (W.colsStack ι) (fun i => a (f i)) ⊚ X.sel f := by
  rw [Stack.diag_eq_lift, sel_lift, Stack.diag_eq_lift]
  simp only [colsStack_total]
  rw [Stack.lift_comp _ (X.sel_on f)]
  simp only [comp_assoc, pr_sel]

theorem diag_scatter (X : C.Ob) (a : κ → C.Arr) :
    (W.colsStack κ).diag (X.colsStack κ) a ⊚ W.scatter f
    = X.scatter f ⊚ (W.colsStack ι).diag (X.colsStack ι) (fun i => a (f i)) := by
  rw [Stack.diag_eq_desc, desc_scatter, Stack.diag_eq_desc]
  simp only [colsStack_total]
  rw [Stack.comp_desc _ (X.scatter_on f)]
  simp only [scatter_inc_assoc]

theorem sel_colsMap (X : C.Ob) (a : C.Arr) :
    W.sel f ⊚ X.colsMap W κ a = X.colsMap W ι a ⊚ X.sel f :=
  W.sel_diag f X (fun _ => a)

theorem colsMap_scatter (X : C.Ob) (a : C.Arr) :
    W.colsMap X κ a ⊚ W.scatter f = X.scatter f ⊚ W.colsMap X ι a :=
  W.diag_scatter f X (fun _ => a)

theorem mono_sel (hf : Function.Surjective f) : (W.sel f).Mono := by
  choose g hg using hf
  apply mono_of_left_inv (g := W.sel g)
  exact (W.sel_comp_sel g f).trans (by rw [show f ∘ g = _root_.id from funext hg, sel_id]; rfl)

theorem epi_scatter (hf : Function.Surjective f) : (W.scatter f).Epi := by
  choose g hg using hf
  apply epi_of_right_inv (g := W.scatter g)
  exact (W.scatter_comp_scatter g f).trans
    (by rw [show f ∘ g = _root_.id from funext hg, scatter_id]; rfl)

theorem sel_inc (hf : Function.Injective f) (i : ι) :
    W.sel f ⊚ (W.colsStack κ).inc (f i) = (W.colsStack ι).inc i := by
  refine (W.colsStack ι).pr_ext (X := W)
    ((W.sel_on f).comp ((W.colsStack κ).inc_on _)) ((W.colsStack ι).inc_on _) (fun j => ?_)
  rw [pr_sel_assoc]
  by_cases h : j = i
  · rw [h, Stack.pr_inc, Stack.pr_inc]; rfl
  · rw [Stack.pr_inc_ne _ (hf.ne h), Stack.pr_inc_ne _ h]; rfl

theorem sel_scatter (hf : Function.Injective f) :
    W.sel f ⊚ W.scatter f = (W.cols ι).id := by
  refine (W.colsStack ι).inc_ext ((W.sel_on f).comp (W.scatter_on f)) ⟨rfl,rfl⟩ (fun i => ?_)
  rw [comp_assoc, scatter_inc, sel_inc W f hf, id_comp]
  exact (W.colsStack ι).tgt_inc i

theorem epi_sel (hf : Function.Injective f) : (W.sel f).Epi :=
  epi_of_right_inv (W.sel_scatter f hf)

theorem mono_scatter (hf : Function.Injective f) : (W.scatter f).Mono :=
  mono_of_left_inv (W.sel_scatter f hf)

theorem pr_scatter (hf : Function.Injective f) (i : ι) :
    (W.colsStack κ).pr (f i) ⊚ W.scatter f = (W.colsStack ι).pr i := by
  rw [← W.pr_sel f, comp_assoc, W.sel_scatter f hf]
  exact comp_id ((W.colsStack ι).src_pr _)

theorem pr_scatter_not_mem (j : κ) (hj : j ∉ Set.range f) :
    (W.colsStack κ).pr j ⊚ W.scatter f = (W.cols ι).zero W := by
  refine (W.colsStack ι).inc_ext (((W.colsStack κ).pr_on _).comp (W.scatter_on f))
    ⟨rfl,rfl⟩ (fun i => ?_)
  rw [comp_assoc, scatter_inc, Stack.pr_inc_ne _ (fun he => hj ⟨i, he.symm⟩)]
  simp

theorem iso_sel (hf : Function.Bijective f) : (W.sel f).Iso :=
  ⟨W.mono_sel f hf.surjective, W.epi_sel f hf.injective⟩

theorem iso_scatter (hf : Function.Bijective f) : (W.scatter f).Iso :=
  ⟨W.mono_scatter f hf.injective, W.epi_scatter f hf.surjective⟩

theorem sel_equiv (e : ι ≃ κ) : W.sel e = W.scatter e.symm := by
  refine (W.colsStack ι).pr_ext (W.sel_on _) (W.scatter_on _) (fun i => ?_)
  rw [pr_sel]
  exact (by simpa using (W.pr_scatter _ e.symm.injective (e i)).symm)

theorem sel_box_le (U : κ → C.Cut) :
    (W.sel f).map ((W.colsStack κ).box U) ≤ (W.colsStack ι).box (fun i => U (f i)) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [Stack.mem_box]
  refine ⟨(W.sel_on f).apply_mem x, fun i => ?_⟩
  rw [pr_sel_apply]
  exact (W.colsStack κ).pr_mem_of_mem_box hx _

theorem scatter_box_le (U : κ → C.Cut) :
    (W.scatter f).map ((W.colsStack ι).box (fun i => U (f i))) ≤ (W.colsStack κ).box U := by
  rw [Stack.map_box_le_iff]
  intro i
  rw [scatter_inc]
  exact (W.colsStack κ).map_inc_le_box U (f i)

theorem sel_box (hf : Function.Injective f) (U : κ → C.Cut) :
    (W.sel f).map ((W.colsStack κ).box U) = (W.colsStack ι).box (fun i => U (f i)) := by
  refine le_antisymm (W.sel_box_le f U) ?_
  intro x hx
  refine ⟨W.scatter f x, W.scatter_box_le f U ⟨x,hx,rfl⟩, ?_⟩
  rw [← comp_apply, W.sel_scatter f hf]
  exact id_apply ((W.colsStack ι).box_le_full _ hx)

variable {α : Type*} {S T R : Finset α}

theorem colsRes_self : W.colsRes (S := S) (T := S) (fun _ h => h) = (W.cols S).id :=
  W.sel_id

theorem colsPad_self : W.colsPad (S := S) (T := S) (fun _ h => h) = (W.cols S).id :=
  W.scatter_id

theorem colsRes_comp (h : S ⊆ T) (h' : T ⊆ R) :
    W.colsRes h ⊚ W.colsRes h' = W.colsRes (h.trans h') :=
  W.sel_comp_sel _ _

theorem colsPad_comp (h : S ⊆ T) (h' : T ⊆ R) :
    W.colsPad h' ⊚ W.colsPad h = W.colsPad (h.trans h') :=
  W.scatter_comp_scatter _ _

theorem colsRes_colsPad (h : S ⊆ T) :
    W.colsRes h ⊚ W.colsPad h = (W.cols S).id :=
  W.sel_scatter _ (Set.inclusion_injective _)

theorem epi_colsRes (h : S ⊆ T) : (W.colsRes h).Epi :=
  epi_of_right_inv (W.colsRes_colsPad h)

theorem mono_colsPad (h : S ⊆ T) : (W.colsPad h).Mono :=
  mono_of_left_inv (W.colsRes_colsPad h)

theorem pr_colsPad_of_mem (h : S ⊆ T) (i : T) (hi : i.val ∈ S) :
    (W.colsStack T).pr i ⊚ W.colsPad h = (W.colsStack S).pr ⟨i,hi⟩ :=
  W.pr_scatter (Set.inclusion (show (S : Set α) ⊆ T from h))
    (Set.inclusion_injective _) ⟨i,hi⟩

theorem pr_colsPad_of_not_mem (h : S ⊆ T) (i : T) (hi : i.val ∉ S) :
    (W.colsStack T).pr i ⊚ W.colsPad h = (W.cols S).zero W := by
  refine W.pr_scatter_not_mem _ _ ?_
  rintro ⟨j,rfl⟩; exact hi j.property

theorem mem_ker_sel (x : C.El) :
    x ∈ (W.sel f).ker ↔
      x ∈ (W.cols κ).full ∧ ∀ i, (W.colsStack κ).pr (f i) x = 0 := by
  rw [mem_ker]
  refine and_congr_right (fun _ => ⟨fun h i => ?_, fun h => ?_⟩)
  · rw [← W.pr_sel_apply f, h, map_zero]
  · refine (W.colsStack ι).el_ext ((W.sel_on f).apply_mem x) (Cut.zero_mem _) (fun i => ?_)
    rw [pr_sel_apply, map_zero]
    exact h i

theorem mem_ker_colsRes (h : S ⊆ T) (x : C.El) :
    x ∈ (W.colsRes h).ker ↔
      x ∈ (W.cols T).full ∧ ∀ i : T, i.val ∈ S → (W.colsStack T).pr i x = 0 := by
  rw [mem_ker_sel]
  exact and_congr_right fun _ =>
    ⟨fun hh i hi => hh ⟨i,hi⟩, fun hh i => hh _ i.property⟩

theorem mem_im_colsPad (h : S ⊆ T) (x : C.El) :
    x ∈ (W.colsPad h).im ↔
      x ∈ (W.cols T).full ∧ ∀ i : T, i.val ∉ S → (W.colsStack T).pr i x = 0 := by
  rw [mem_im]
  constructor
  · rintro ⟨y, _, rfl⟩
    exact ⟨(W.colsPad_on h).apply_mem _,
      fun i hi => congr_apply (W.pr_colsPad_of_not_mem h i hi) _⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨W.colsRes h x, (W.colsRes_on h).apply_mem _, ?_⟩
    refine (W.colsStack T).el_ext ((W.colsPad_on h).apply_mem _) hx (fun i => ?_)
    rw [← comp_apply]
    by_cases hi : i.val ∈ S
    · rw [W.pr_colsPad_of_mem h i hi, pr_sel_apply]
      rfl
    · rw [W.pr_colsPad_of_not_mem h i hi, hx' i hi]
      rfl

theorem exact_colsPad_colsRes (h : S ⊆ T) (h' : R ⊆ T)
    (hr : ∀ i ∈ T, i ∈ R ↔ i ∉ S) :
    ShortExact (W.colsPad h) (W.colsRes h') := by
  refine ⟨⟨rfl, Cut.ext (fun x => ?_)⟩, W.mono_colsPad h, W.epi_colsRes h'⟩
  rw [mem_im_colsPad, mem_ker_colsRes]
  exact and_congr_right fun _ => forall_congr' fun i => by rw [hr i i.property]

theorem inf_comap_colsRes_box (h : S ⊆ T) {U V : C.Cut} (huv : U ≤ V)
    [DecidableEq α] :
    (W.colsStack T).box (fun _ => V) ⊓
        (W.colsRes h).comap ((W.colsStack S).box (fun _ => U))
    = (W.colsStack T).box (fun i => if i.val ∈ S then U else V) := by
  refine Cut.ext (fun x => ?_)
  rw [Cut.mem_inf, mem_comap, Stack.mem_box, Stack.mem_box, Stack.mem_box]
  simp only [pr_sel_apply]
  constructor
  · rintro ⟨⟨hx,hv⟩,_,_,hu⟩
    refine ⟨hx, fun i => ?_⟩
    split
    · exact hu ⟨i, ‹_›⟩
    · exact hv i
  · rintro ⟨hx, hx'⟩
    refine ⟨⟨hx, fun i => ?_⟩, hx, (W.colsRes_on h).apply_mem _, fun i => ?_⟩
    · specialize hx' i
      split at hx'
      · exact huv hx'
      · exact hx'
    · specialize hx' ⟨i, h i.property⟩
      rw [ite_eq_left (show (⟨i, h i.property⟩ : T).val ∈ S from i.property)] at hx'
      exact hx'

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
