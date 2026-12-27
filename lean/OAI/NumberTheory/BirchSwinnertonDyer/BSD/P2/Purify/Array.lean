module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.DirectSum

/-!
Arrays of PP cuts: copies, stacking direct summands, flattening.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat FM
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

namespace BSD.P2.Purify

variable {C : Type*} [Category* C] [Abelian C]
variable {I J K : Type} [Finite I] [Finite J] [Finite K]
variable {X Y : C}

open Power

lemma size_push_mono [Length C] (S : Subobject X) (f : X ⟶ Y) [Mono f] :
    size (S.push f) = size S := by
  change (Length.std C).size (imageSubobject (S.arrow ≫ f)) = _
  rw [imageSubobject_mono, Len.size_mk]
  rfl

namespace PCut

/-- Same cut independently in every coordinate. -/
def copies (I : Type) [Finite I] (S : Subobject X) : PCut X I :=
  directSum fun _ => S

@[simp] lemma mem_rows_copies {S : Subobject X} {x : I → El X} :
    x ∈ rows (copies I S) ↔ ∀ i, x i ∈ S :=
  tuple_mem_directSum ..

variable (I) in
lemma copies_mono : Monotone (copies (X := X) I) :=
  fun _ _ h => directSum_mono (fun _ => h)

@[simp] lemma copies_top : copies (X := X) I ⊤ = ⊤ := directSum_top
@[simp] lemma copies_bot : copies (X := X) I ⊥ = ⊥ := directSum_bot

variable (I) in
@[simp] lemma copies_inf (S T : Subobject X) :
    copies I (S ⊓ T) = copies I S ⊓ copies I T :=
  directSum_inf (fun _ => S) _

variable (I) in
@[simp] lemma copies_sup (S T : Subobject X) :
    copies I (S ⊔ T) = copies I S ⊔ copies I T :=
  directSum_sup (fun _ => S) _

variable (I) in
@[simp] lemma size_copies [Length C] (S : Subobject X) :
    size (copies I S) = Nat.card I * size S := by
  let := Fintype.ofFinite I
  exact (size_directSum (fun _ : I => S)).trans (by simp [Nat.card_eq_fintype_card])

lemma copies_eq_inf_label {K : Type} [Fintype K] (S : Subobject X) :
    copies K S = Finset.univ.inf (fun k => label k S) := by
  apply rows_ext
  intro x
  rw [mem_rows_copies, mem_rows]
  simp [label]

variable (I) in
lemma pull_map_copies (f : X ⟶ Y) (T : Subobject Y) :
    pull (Power.map I f) (copies I T) = copies I (T.pull f) :=
  pull_map_directSum (fun _ => f) _

variable (I) in
lemma push_map_copies (f : X ⟶ Y) (S : Subobject X) :
    push (Power.map I f) (copies I S) = copies I (S.push f) :=
  push_map_directSum (fun _ => f) _

/-! ### Stacking -/

section Stack

variable {F : K → C}

def stackEl (F : K → C) (I : Type) [Finite I] :
    El (⨁ fun k => Power (F k) I) ≃ₗ[R C] El (Power (⨁ F) I) :=
  let e : ((k : K) → I → El (F k)) ≃ₗ[R C] (I → (k : K) → El (F k)) :=
    { toFun := fun x i k => x k i
      invFun := fun x k i => x i k
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (tuple _).symm ≪≫ₗ (LinearEquiv.piCongrRight fun _ => pack.symm) ≪≫ₗ e ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ => tuple F) ≪≫ₗ pack

/-- Direct sum of PP cuts on different bases. -/
def stack (A : (k : K) → PCut (F k) I) : PCut (⨁ F) I :=
  push (isoOfEl (stackEl F I)).hom (directSum A)


lemma stackEl_symm_pack (x : I → El (⨁ F)) :
    (stackEl F I).symm (pack x) =
    tuple _ (fun k => pack (fun i => ap (biproduct.π F k) (x i))) := by
  change tuple _ (fun k => pack (fun i => ap (biproduct.π F k)
    (pack.symm (pack x) i))) = _
  rw [pack.symm_apply_apply]

@[simp] lemma mem_rows_stack {A : (k : K) → PCut (F k) I} {x : I → El (⨁ F)} :
    x ∈ rows (stack A) ↔
      ∀ k, (fun i => ap (biproduct.π F k) (x i)) ∈ rows (A k) := by
  rw [mem_rows, stack, push_iso, mem_pull, ap_isoOfEl_inv, stackEl_symm_pack,
    tuple_mem_directSum]
  rfl

lemma stack_mono {A B : (k : K) → PCut (F k) I} (h : ∀ k, A k ≤ B k) :
    stack A ≤ stack B :=
  push_mono _ (directSum_mono h)

lemma stack_inf (A B : (k : K) → PCut (F k) I) :
    stack (fun k => A k ⊓ B k) = stack A ⊓ stack B := by
  unfold stack; rw [directSum_inf, push_inf]

lemma stack_sup (A B : (k : K) → PCut (F k) I) :
    stack (fun k => A k ⊔ B k) = stack A ⊔ stack B := by
  unfold stack; rw [directSum_sup, push_sup]

lemma stack_label (i : I) (S : (k : K) → Subobject (F k)) :
    stack (fun k => label i (S k)) = label i (directSum S) := by
  apply rows_ext
  intro
  simp [mem_directSum]

variable (F) in
lemma stack_add (i j k : I) :
    stack (fun l => add (F l) i j k) = add (⨁ F) i j k := by
  apply rows_ext
  intro x
  simp only [mem_rows_stack, rows_add, Rows.mem_add, ← map_add]
  exact ⟨biproduct_ext, fun h _ => congrArg _ h⟩

lemma stack_pullVar (f : I → J) (A : (k : K) → PCut (F k) I) :
    stack (fun k => pullVar f (A k)) = pullVar f (stack A) := by
  apply rows_ext
  intro; simp

lemma stack_pushVar (f : I → J) (A : (k : K) → PCut (F k) J) :
    stack (fun k => pushVar f (A k)) = pushVar f (stack A) := by
  apply rows_ext
  intro x
  simp only [mem_rows_stack, rows_pushVar, Rows.mem_push]
  constructor
  · intro h
    choose y hy hy' using h
    refine ⟨fun j => tuple _ (fun k => y k j), by simpa using hy, ?_⟩
    funext i
    apply biproduct_ext
    intro k
    rw [ap_π_tuple]
    exact congrFun (hy' k) i
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨_, hy k, rfl⟩

variable (I) in
lemma stack_copies (S : (k : K) → Subobject (F k)) :
    stack (fun k => copies I (S k)) = copies I (directSum S) := by
  apply rows_ext
  intro
  simp only [mem_rows_stack, mem_rows_copies, mem_directSum]
  exact forall_comm

lemma eval_directSum {L : Type*} (s : (k : K) → L → Subobject (F k)) (a : Fml L I) :
    a.eval (fun l => directSum (fun k => s k l)) = stack (fun k => a.eval (s k)) := by
  apply rows_ext
  intro x
  rw [mem_rows_stack]
  have h := a.uses_of_all (fun _ => True) (fun _ => trivial)
  exact h.eval_pi_iff (tuple F).symm.toAddEquiv (fun _ _ => mem_directSum _)

end Stack

lemma size_stack {K : Type} [Fintype K] {F : K → C} [Length C]
    (A : (k : K) → PCut (F k) I) :
    size (stack A) = ∑ k, size (A k) := by
  rw [stack, size_push_mono, size_directSum]

/-! ### Flattening -/

/-- Flatten the outer power (index `I`) of an inner power (index `J`).
Use `J × I` order, viewing the outer index as a column index. -/
def flatEl (X : C) (J I : Type) [Finite J] [Finite I] :
    El (Power (Power X J) I) ≃ₗ[R C] El (Power X (J × I)) :=
  let e : (I → J → El X) ≃ₗ[R C] (J × I → El X) :=
    { toFun := fun x ji => x ji.2 ji.1
      invFun := fun x i j => x (j, i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  pack.symm ≪≫ₗ (LinearEquiv.piCongrRight fun _ => pack.symm) ≪≫ₗ e ≪≫ₗ pack

def flat : PCut (Power X J) I ≃o PCut X (J × I) :=
  pushOrderIso (isoOfEl (flatEl X J I)).hom

lemma flatEl_symm_pack (x : J × I → El X) :
    (flatEl X J I).symm (pack x) = pack (fun i => pack (fun j => x (j, i))) := by
  change pack (fun i => pack (fun j => pack.symm (pack x) (j, i))) = _
  rw [pack.symm_apply_apply]

@[simp] lemma mem_rows_flat {A : PCut (Power X J) I} {x : J × I → El X} :
    x ∈ rows (flat A) ↔ (fun i => pack (fun j => x (j, i))) ∈ rows A := by
  rw [mem_rows, flat, pushOrderIso_apply, push_iso, mem_pull, ap_isoOfEl_inv, flatEl_symm_pack]
  rfl

@[simp] theorem size_flat [Length C] (A : PCut (Power X J) I) :
    size (flat A) = size A :=
  size_push_mono _ _

lemma flat_label (i : I) (S : PCut X J) :
    flat (label i S) = pullVar (fun j => (j,i)) S := by
  apply rows_ext
  intro x
  simp [pack_mem]

variable (I J) in
lemma flat_copies_copies (S : Subobject X) :
    flat (copies I (copies J S)) = copies (J × I) S := by
  apply rows_ext
  intro
  simp only [mem_rows_flat, mem_rows_copies, pack_mem, Prod.forall]
  exact forall_comm

lemma flat_add {J : Type} [Fintype J] (i k l : I) :
    flat (add (Power X J) i k l) =
      Finset.univ.inf (fun j => add X (j,i) (j,k) (j,l)) := by
  apply rows_ext
  intro x
  rw [mem_rows_flat, rows_add, Rows.mem_add, ← map_add, pack.injective.eq_iff, mem_rows, mem_finset_inf]
  simp [pack_mem, funext_iff]

lemma flat_pullVar (f : I → K) (A : PCut (Power X J) I) :
    flat (pullVar f A) = pullVar (Prod.map id f) (flat A) := by
  apply rows_ext
  intro
  simp

lemma flat_pushVar (f : I → K) (A : PCut (Power X J) K) :
    flat (pushVar f A) = pushVar (Prod.map id f) (flat A) := by
  apply rows_ext
  intro x
  simp only [rows_pushVar, Rows.mem_push, mem_rows_flat]
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨fun jk => pack.symm (y jk.2) jk.1, by simpa using hy, ?_⟩
    funext ⟨j, i⟩
    change pack.symm (y (f i)) j = _
    have hi : y (f i) = _ := congrFun he i
    rw [hi, pack.symm_apply_apply]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, rfl⟩

/-- Column-row construction for PP cuts. -/
def box (A : PCut X J) (B : PCut X I) : PCut X (J × I) :=
  flat (copies I A ⊓ (stack fun _ : J => B))

@[simp] lemma mem_rows_box {A : PCut X J} {B : PCut X I} {x : J × I → El X} :
    x ∈ rows (box A B) ↔
      (∀ i, (fun j => x (j,i)) ∈ rows A) ∧
      (∀ j, (fun i => x (j,i)) ∈ rows B) := by
  rw [box, mem_rows_flat, rows_inf, AddSubgroup.mem_inf, mem_rows_copies]
  simp only [pack_mem]
  apply and_congr_right
  intro
  exact (mem_rows_stack (A := fun _ : J => B)
    (x := fun i => tuple (fun _ => X) (fun j => x (j,i)))).trans (by simp)

lemma box_eval {L : Type*} (A : PCut X J) (s : L → Subobject X) (a : Fml L I) :
    box A (a.eval s) = flat (copies I A ⊓ a.eval (fun l => copies J (s l))) := by
  have h : a.eval (fun l => copies J (s l)) = stack (fun _ : J => a.eval s) :=
    eval_directSum (fun _ : J => s) a
  rw [h]
  rfl

end PCut
end BSD.P2.Purify

end OAI.NumberTheory.BirchSwinnertonDyer
