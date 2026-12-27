module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Reindex

/-!
# Indexed tensors of subobjects

Finite-family generalizations of binary tensor lemmas, including
`tensorAll_inf`, `push_tensorAll`, and compatibility with the `tensorPi`
reindexing isomorphisms. We also treat cylinders (single-coordinate subobjects).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSD.SharedCat

variable {C : Type*} [Category* C] [MonoidalCategory C] {ι : Type*}
variable {X Y : ι → C}

namespace BSD.SharedCat

instance [TensorRightExact C] (s : List ι) (f : ∀ i, X i ⟶ Y i) [∀ i, Epi (f i)] :
    Epi (tensorList.map f s) := by
  induction s with
  | nil =>
    change Epi (𝟙 (𝟙_ C))
    infer_instance
  | cons i s ih =>
    change Epi (f i ⊗ₘ tensorList.map f s)
    infer_instance

instance [TensorExact C] (s : List ι) (f : ∀ i, X i ⟶ Y i) [∀ i, Mono (f i)] :
    Mono (tensorList.map f s) := by
  induction s with
  | nil =>
    change Mono (𝟙 (𝟙_ C))
    infer_instance
  | cons i s ih =>
    change Mono (f i ⊗ₘ tensorList.map f s)
    infer_instance

instance [Finite ι] [TensorRightExact C] (f : ∀ i, X i ⟶ Y i) [∀ i, Epi (f i)] :
    Epi (tensorPi.map f) :=
  inferInstanceAs (Epi (tensorList.map f _))

instance [Finite ι] [TensorExact C] (f : ∀ i, X i ⟶ Y i) [∀ i, Mono (f i)] :
    Mono (tensorPi.map f) :=
  inferInstanceAs (Mono (tensorList.map f _))

end BSD.SharedCat

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject

variable [Abelian C]

section Basic
variable [Finite ι]

lemma tensorAll_def (A : ∀ i, Subobject (X i)) :
    tensorAll A = imageSubobject (tensorPi.map (fun i => (A i).arrow)) := rfl

lemma tensorAll_mk (f : ∀ i, X i ⟶ Y i) [∀ i, Mono (f i)] :
    tensorAll (fun i => mk (f i)) = imageSubobject (tensorPi.map f) := by
  rw [tensorAll_def]
  rw [← funext (fun i => underlyingIso_hom_comp_eq_mk (f i)), tensorPi.map_comp, image_comp_epi]

@[simp] lemma tensorAll_top (X : ι → C) :
    tensorAll (fun i => (⊤ : Subobject (X i))) = ⊤ := by
  simp_rw [top_eq_id]
  rw [tensorAll_mk, tensorPi.map_id, imageSubobject_mono]

lemma tensorAll_image [TensorRightExact C] (f : ∀ i, X i ⟶ Y i) :
    tensorAll (fun i => imageSubobject (f i)) = imageSubobject (tensorPi.map f) := by
  change tensorAll (fun i => mk (image.ι (f i))) = _
  rw [tensorAll_mk, ← image_comp_epi (tensorPi.map (fun i => factorThruImage (f i)))]
  simp

lemma push_tensorAll [TensorRightExact C] (f : ∀ i, X i ⟶ Y i)
    (A : ∀ i, Subobject (X i)) :
    push (tensorPi.map f) (tensorAll A) = tensorAll (fun i => (A i).push (f i)) := by
  rw [tensorAll_def, ← image_comp, tensorPi.map_map, ← tensorAll_image]
  rfl

/-- Canonical map to the underlying object of a tensor product of subobjects. -/
def tensorAllπ (A : ∀ i, Subobject (X i)) :
    tensorPi (fun i => (A i : C)) ⟶ (tensorAll A : C) :=
  factorThruImageSubobject (tensorPi.map (fun i => (A i).arrow))

@[reassoc (attr := simp)] lemma tensorAllπ_arrow (A : ∀ i, Subobject (X i)) :
    tensorAllπ A ≫ (tensorAll A).arrow = tensorPi.map (fun i => (A i).arrow) :=
  imageSubobject_arrow_comp _

instance (A : ∀ i, Subobject (X i)) : Epi (tensorAllπ A) :=
  show Epi (factorThruImageSubobject (tensorPi.map (fun i => (A i).arrow))) from inferInstance

instance (A : ∀ i, Subobject (X i)) [Mono (tensorPi.map (fun i => (A i).arrow))] :
    IsIso (tensorAllπ A) := by
  have : Mono (tensorAllπ A ≫ (tensorAll A).arrow) := by rw [tensorAllπ_arrow]; infer_instance
  have := mono_of_mono (tensorAllπ A) (tensorAll A).arrow
  exact isIso_of_mono_of_epi _

end Basic

section Exact

variable [TensorExact C]

private def tList (s : List ι) (A : ∀ i, Subobject (X i)) :
    Subobject (tensorList X s) :=
  imageSubobject (tensorList.map (fun i => (A i).arrow) s)

private lemma tList_cons (s : List ι) (i : ι) (A : ∀ j, Subobject (X j)) :
    tList (i :: s) A = (A i).tensor (tList s A) := by
  change imageSubobject ((A i).arrow ⊗ₘ tensorList.map (fun j => (A j).arrow) s) = _
  rw [← tensor_image, imageSubobject_mono, mk_arrow]
  rfl

/-- Tensoring preserves pairwise meets, jointly in all the factors. -/
lemma tensorAll_inf [Finite ι] (A B : ∀ i, Subobject (X i)) :
    tensorAll (fun i => A i ⊓ B i) = tensorAll A ⊓ tensorAll B := by
  suffices h : ∀ s : List ι, tList s (fun i => A i ⊓ B i) = tList s A ⊓ tList s B from
    h (tensorPi.indices ι)
  intro s
  induction s with
  | nil =>
    exact (inf_idem (tList [] A)).symm
  | cons i s ih =>
    simp only [tList_cons, ih]
    exact tensor_inf_inf (A i) (B i) (tList s A) (tList s B)

lemma pull_tensorAll [Finite ι] (f : ∀ i, X i ⟶ Y i) (A : ∀ i, Subobject (Y i)) :
    pull (tensorPi.map f) (tensorAll A) =
    kernelSubobject (tensorPi.map f) ⊔ tensorAll (fun i => (A i).pull (f i)) := by
  rw [← pull_push, push_tensorAll]
  simp_rw [push_pull]
  rw [tensorAll_inf, tensorAll_image, ← push_pull, pull_push_of_le (kernel_le_pull _ _)]

end Exact

section Reindex

variable [SymmetricCategory C]
variable {κ : Type*} [Finite ι] [Finite κ]

lemma push_tensorAll_empty [IsEmpty ι] (A : ∀ i, Subobject (X i)) :
    push (tensorPi.empty X).hom (tensorAll A) = ⊤ := by
  rw [tensorAll_def, ← image_comp, tensorPi.empty_naturality, image_eq_top_iff]
  infer_instance

lemma push_tensorAll_singleton [Subsingleton ι] (i : ι) (A : ∀ i, Subobject (X i)) :
    push (tensorPi.singleton i X).hom (tensorAll A) = A i := by
  rw [tensorAll_def, ← image_comp, tensorPi.singleton_naturality, image_comp_epi,
    imageSubobject_mono, mk_arrow]

lemma push_tensorAll_reindex (e : ι ≃ κ) {Z : κ → C} (A : ∀ j, Subobject (Z j)) :
    push (tensorPi.reindex e Z).hom (tensorAll (fun i => A (e i))) = tensorAll A := by
  rw [tensorAll_def, ← image_comp, tensorPi.reindex_naturality e (fun j => (A j).arrow),
    image_comp_epi, tensorAll_def]

lemma push_tensorAll_reindex_inv (e : ι ≃ κ) {Z : κ → C} (A : ∀ j, Subobject (Z j)) :
    push (tensorPi.reindex e Z).inv (tensorAll A) = tensorAll (fun i => A (e i)) := by
  rw [← push_tensorAll_reindex e A, ← push_comp, Iso.hom_inv_id, push_id]

variable [TensorRightExact C]

lemma push_tensorAll_sigma {J : ι → Type*} [∀ i, Finite (J i)]
    {Z : (Σ i, J i) → C} (A : ∀ k, Subobject (Z k)) :
    push (tensorPi.sigma Z).hom (tensorAll A) =
    tensorAll (fun i => tensorAll (fun j => A ⟨i,j⟩)) := by
  rw [tensorAll_def, ← image_comp, tensorPi.sigma_naturality, image_comp_epi,
    ← tensorAll_image]
  rfl

lemma push_tensorAll_prod {Z : ι × κ → C} (A : ∀ k, Subobject (Z k)) :
    push (tensorPi.prod Z).hom (tensorAll A) =
    tensorAll (fun i => tensorAll (fun j => A (i,j))) := by
  rw [tensorAll_def, ← image_comp, tensorPi.prod_naturality, image_comp_epi,
    ← tensorAll_image]
  rfl

lemma push_tensorAll_sum {Z : ι ⊕ κ → C} (A : ∀ k, Subobject (Z k)) :
    push (tensorPi.sum Z).hom (tensorAll A) =
    (tensorAll (fun i => A (.inl i))).tensor (tensorAll (fun j => A (.inr j))) := by
  rw [tensorAll_def, ← image_comp, tensorPi.sum_naturality, image_comp_epi, ← tensor_image]
  rfl

lemma push_tensorAll_split (p : ι → Prop) (A : ∀ i, Subobject (X i)) :
    push (tensorPi.split p X).hom (tensorAll A) =
    (tensorAll (fun i : {i // p i} => A i.1)).tensor
      (tensorAll (fun i : {i // ¬ p i} => A i.1)) := by
  rw [tensorAll_def, ← image_comp, tensorPi.split_naturality, image_comp_epi, ← tensor_image]
  rfl

lemma push_tensorAll_extract (i : ι) (A : ∀ j, Subobject (X j)) :
    push (tensorPi.extract i X).hom (tensorAll A) =
    (A i).tensor (tensorAll (fun j : {j // j ≠ i} => A j.1)) := by
  rw [tensorAll_def, ← image_comp, tensorPi.extract_naturality, image_comp_epi,
    ← tensor_image, imageSubobject_mono, mk_arrow]
  rfl

lemma push_tensorAll_congr_inv (e : ι ≃ κ) {Z : κ → C} (f : ∀ i, X i ≅ Z (e i))
    (A : ∀ j, Subobject (Z j)) :
    push (tensorPi.congr (Y := Z) e f).inv (tensorAll A) =
    tensorAll (fun i => push (f i).inv (A (e i))) := by
  have hc : (tensorPi.congr (Y := Z) e f).inv =
      (tensorPi.reindex e Z).inv ≫ tensorPi.map (fun i => (f i).inv) := by
    apply Token.ext_pi; intro x; simp
  rw [hc, push_comp, push_tensorAll_reindex_inv, push_tensorAll]

lemma push_tensorAll_distribute (A : ∀ i, Subobject (X i)) (B : ∀ i, Subobject (Y i)) :
    push (tensorPi.distribute X Y).hom (tensorAll (fun i => (A i).tensor (B i))) =
    (tensorAll A).tensor (tensorAll B) := by
  simp_rw [tensor_def]
  rw [tensorAll_image, ← image_comp, tensorPi.distribute_naturality, image_comp_epi,
    ← tensor_image, ← tensorAll_def, ← tensorAll_def, tensor_def]

end Reindex

section Cylinder
variable [Finite ι]

open Classical in
/-- The cylinder imposing A at coordinate i only. -/
def cylinder (X : ι → C) (i : ι) (A : Subobject (X i)) : Subobject (tensorPi X) :=
  tensorAll (Function.update (fun _ => ⊤) i A)

open Classical in
lemma cylinder_eq (i : ι) (A : Subobject (X i)) (B : ∀ j, Subobject (X j))
    (hi : A = B i) (hj : ∀ j, j ≠ i → B j = ⊤) :
    cylinder X i A = tensorAll B :=
  congrArg tensorAll (Function.update_eq_iff.mpr ⟨hi, fun j h => (hj j h).symm⟩)

lemma cylinder_def [DecidableEq ι] (i : ι) (A : Subobject (X i)) :
    cylinder X i A = tensorAll (Function.update (fun _ => ⊤) i A) :=
  cylinder_eq i A _ (by simp) (fun j h => by simp [h])

@[simp] lemma cylinder_top (X : ι → C) (i : ι) : cylinder X i ⊤ = ⊤ :=
  (cylinder_eq (X := X) i ⊤ (fun _ => ⊤) rfl (by simp)).trans (tensorAll_top X)

lemma tensorAll_le_cylinder (A : ∀ i, Subobject (X i)) (i : ι)
    {B : Subobject (X i)} (h : A i ≤ B) : tensorAll A ≤ cylinder X i B := by
  classical
  rw [cylinder_def]
  refine tensorAll_mono fun j => ?_
  by_cases he : j = i
  · subst j; simpa
  · simp [he]

@[gcongr] lemma cylinder_mono (i : ι) {A B : Subobject (X i)} (h : A ≤ B) :
    cylinder X i A ≤ cylinder X i B := by
  classical
  rw [cylinder_def i A]
  exact tensorAll_le_cylinder _ i (by simpa)

lemma cylinder_inf [TensorExact C] (i : ι) (A B : Subobject (X i)) :
    cylinder X i (A ⊓ B) = cylinder X i A ⊓ cylinder X i B := by
  classical
  rw [cylinder_def i A, cylinder_def i B, ← tensorAll_inf]
  exact cylinder_eq _ _ _ (by simp) (fun j h => by simp [h])

lemma tensorAll_finset_inf [TensorExact C] {κ : Type*} (s : Finset κ)
    (A : κ → ∀ i, Subobject (X i)) :
    tensorAll (s.inf A) = s.inf (fun k => tensorAll (A k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty]; exact tensorAll_top X
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, ← ih, ← tensorAll_inf]; rfl

/-- TensorAll is the meet of cylinders; glb formulation to avoid assuming
either a Fintype instance or complete subobject lattices. -/
lemma le_tensorAll_iff [TensorExact C] (A : ∀ i, Subobject (X i))
    (T : Subobject (tensorPi X)) :
    T ≤ tensorAll A ↔ ∀ i, T ≤ cylinder X i (A i) := by
  classical
  let := Fintype.ofFinite ι
  simp_rw [cylinder_def]
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · rw [← cylinder_def]; exact h.trans (tensorAll_le_cylinder A i le_rfl)
  · apply (Finset.le_inf (s := Finset.univ) (fun i _ => h i)).trans
    rw [← tensorAll_finset_inf]
    apply tensorAll_mono
    intro i
    rw [Finset.inf_apply]
    simpa using Finset.inf_le (f := fun j =>
      Function.update (fun k => (⊤ : Subobject (X k))) j (A j) i) (Finset.mem_univ i)

end Cylinder

lemma tensorAll_eq_inf [TensorExact C] [Fintype ι] (A : ∀ i, Subobject (X i)) :
    tensorAll A = (Finset.univ.inf fun i => cylinder X i (A i)) := by
  apply eq_of_forall_le_iff
  intro
  rw [le_tensorAll_iff, Finset.le_inf_iff]
  simp

variable [Finite ι]

lemma tensorAll_eq_iInf [TensorExact C] [SubobjectComplete C] (A : ∀ i, Subobject (X i)) :
    tensorAll A = ⨅ i, cylinder X i (A i) := by
  apply eq_of_forall_le_iff
  intro
  rw [le_tensorAll_iff, le_iInf_iff]

lemma push_cylinder_le [TensorRightExact C] (f : ∀ i, X i ⟶ Y i) (i : ι)
    (A : Subobject (X i)) :
    push (tensorPi.map f) (cylinder X i A) ≤ cylinder Y i (push (f i) A) := by
  classical
  rw [cylinder_def, push_tensorAll]
  exact tensorAll_le_cylinder _ i (by simp)

lemma push_cylinder [TensorRightExact C] (f : ∀ i, X i ⟶ Y i) [∀ i, Epi (f i)] (i : ι)
    (A : Subobject (X i)) :
    push (tensorPi.map f) (cylinder X i A) = cylinder Y i (push (f i) A) := by
  classical
  rw [cylinder_def, push_tensorAll]
  symm
  refine cylinder_eq _ _ _ (by simp) fun j h => ?_
  rw [Function.update_of_ne h, push_top, image_eq_top_iff]
  infer_instance

section Distributivity

variable [SymmetricCategory C] [TensorRightExact C]

lemma push_tensorAll_extract_update [DecidableEq ι] (A : ∀ i, Subobject (X i)) (i : ι)
    (B : Subobject (X i)) :
    push (tensorPi.extract i X).hom (tensorAll (Function.update A i B)) =
    B.tensor (tensorAll (fun j : {j // j ≠ i} => A j.1)) := by
  rw [push_tensorAll_extract, Function.update_self]
  congr 2
  funext j; rw [Function.update_of_ne j.property]

lemma tensorAll_bot (A : ∀ i, Subobject (X i)) (i : ι) (h : A i = ⊥) :
    tensorAll A = ⊥ := by
  apply push_injective (tensorPi.extract i X).hom
  rw [push_tensorAll_extract, h, bot_tensor, push_bot]

lemma tensorAll_update_sup [DecidableEq ι] (A : ∀ i, Subobject (X i)) (i : ι)
    (B B' : Subobject (X i)) :
    tensorAll (Function.update A i (B ⊔ B')) =
    tensorAll (Function.update A i B) ⊔ tensorAll (Function.update A i B') := by
  apply push_injective (tensorPi.extract i X).hom
  simp only [push_sup, push_tensorAll_extract_update, sup_tensor]

lemma push_cylinder_extract (i : ι) (A : Subobject (X i)) :
    push (tensorPi.extract i X).hom (cylinder X i A) =
    A.tensor (⊤ : Subobject (tensorPi (fun j : {j // j ≠ i} => X j.1))) := by
  classical
  rw [cylinder_def, push_tensorAll_extract_update, tensorAll_top]

@[simp] lemma cylinder_bot (X : ι → C) (i : ι) : cylinder X i ⊥ = ⊥ := by
  classical
  rw [cylinder_def]
  exact tensorAll_bot _ i (by simp)

lemma cylinder_sup (i : ι) (A B : Subobject (X i)) :
    cylinder X i (A ⊔ B) = cylinder X i A ⊔ cylinder X i B := by
  classical
  simp only [cylinder_def, tensorAll_update_sup]

end Distributivity

end CategoryTheory.Subobject

end OAI.NumberTheory.BirchSwinnertonDyer
