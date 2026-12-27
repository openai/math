module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Token
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod

/-!
# Reindexing isomorphisms for finite tensor products

Use `token_ext` and `simp` for coherence.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory MonoidalCategory
open Token

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {ι κ : Type*}

namespace tensorList

theorem exists_iso_perm (X : ι → C) {s t : List ι} (h : s.Perm t) :
    ∃ e : tensorList X s ≅ tensorList X t, ∀ x, ap e.hom (list x s) = list x t := by
  induction h with
  | nil => exact ⟨Iso.refl _, fun _ => ap_id _⟩
  | @cons i s t _ ih =>
    obtain ⟨e, he⟩ := ih
    simp only [tensorList, list]
    exact ⟨whiskerLeftIso _ e, by simp [he]⟩
  | swap =>
    simp only [tensorList, list]
    exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _, by simp⟩
  | trans _ _ ih ih' =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := ih'
    exact ⟨e ≪≫ e', by simp [he, he']⟩

/-- Reexpress a tensor indexed by `s.map p`. -/
def ofMap (p : ι → κ) (X : κ → C) : (s : List ι) →
    (tensorList X (s.map p) ≅ tensorList (fun i => X (p i)) s)
  | [] => Iso.refl _
  | i::s => whiskerLeftIso (X (p i)) (ofMap p X s)

@[simp]
theorem ap_ofMap_hom (p : ι → κ) (X : κ → C) (x : ∀ i, Token (X i)) (s : List ι) :
    ap (ofMap p X s).hom (list x _) = list (fun i => x (p i)) s := by
  induction s with
  | nil => exact ap_id _
  | cons i s ih =>
    exact (ap_whiskerLeft (ofMap p X s).hom (x (p i)) (list x (s.map p))).trans
      (congrArg (x (p i)).tensor ih)

/-- Separate an appended list. -/
def append (X : ι → C) : (s t : List ι) →
    (tensorList X (s ++ t) ≅ tensorList X s ⊗ tensorList X t)
  | [], _ => (λ_ _).symm
  | i::s, t => whiskerLeftIso (X i) (append X s t) ≪≫ (α_ _ _ _).symm

@[simp]
theorem ap_append_hom (X : ι → C) (x : ∀ i, Token (X i)) (s t : List ι) :
    ap (append X s t).hom (list x _) = (list x s).tensor (list x t) := by
  induction s with
  | nil => exact ap_leftUnitor_inv _
  | cons i s ih =>
    simp only [List.cons_append, tensorList, append, list, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.symm_hom, ap_comp, ap_whiskerLeft, ih, ap_associator_inv]

/-- Separate a flat map along a list. -/
def flatMap (X : κ → C) (p : ι → List κ) : (s : List ι) →
    (tensorList X (s.flatMap p) ≅ tensorList (fun i => tensorList X (p i)) s)
  | [] => Iso.refl _
  | i::s => append X (p i) (s.flatMap p) ≪≫ whiskerLeftIso _ (flatMap X p s)

@[simp]
theorem ap_flatMap_hom (X : κ → C) (x : ∀ i, Token (X i)) (p : ι → List κ) (s : List ι) :
    ap (flatMap X p s).hom (list x _) = list (fun i => list x (p i)) s := by
  induction s with
  | nil => exact ap_id _
  | cons i s ih =>
    change ap ((append X (p i) (s.flatMap p)).hom ≫ _ ◁ (flatMap X p s).hom)
      (list x (p i ++ s.flatMap p)) =
      (list x (p i)).tensor (list (fun i => list x (p i)) s)
    rw [ap_comp, ap_append_hom, ap_whiskerLeft, ih]

end tensorList

variable [Finite ι]

namespace tensorPi

private theorem exists_iso_list (X : ι → C) (s : List ι) (hd : s.Nodup) (hs : ∀ i, i ∈ s) :
    ∃ e : tensorPi X ≅ tensorList X s, ∀ x, ap e.hom (pi x) = list x s :=
  tensorList.exists_iso_perm X ((List.perm_ext_iff_of_nodup indices_nodup hd).mpr (by simp [hs]))

/-- Reexpress along an enumeration. -/
def toList (X : ι → C) (s : List ι) (hd : s.Nodup) (hs : ∀ i, i ∈ s) :
    tensorPi X ≅ tensorList X s :=
  (exists_iso_list X s hd hs).choose

@[simp]
theorem ap_toList_hom (X : ι → C) (s : List ι) (hd : s.Nodup) (hs : ∀ i, i ∈ s)
    (x : ∀ i, Token (X i)) :
    ap (toList X s hd hs).hom (pi x) = list x s :=
  (exists_iso_list X s hd hs).choose_spec x

@[simp]
theorem ap_toList_inv (X : ι → C) (s : List ι) (hd : s.Nodup) (hs : ∀ i, i ∈ s)
    (x : ∀ i, Token (X i)) :
    ap (toList X s hd hs).inv (list x s) = pi x := by
  rw [ap_inv_eq_iff, ap_toList_hom]

variable [Finite κ]

/-- Reindex a tensor product. -/
def reindex (e : ι ≃ κ) (Y : κ → C) :
    tensorPi (fun i => Y (e i)) ≅ tensorPi Y :=
  (toList Y ((indices ι).map e) (indices_nodup.map e.injective) (by simp; exact e.surjective) ≪≫
    tensorList.ofMap e Y (indices ι)).symm

@[simp]
theorem ap_reindex_inv (e : ι ≃ κ) (Y : κ → C) (y : ∀ j, Token (Y j)) :
    ap (reindex e Y).inv (pi y) = pi (fun i => y (e i)) := by
  erw [reindex, Iso.symm_inv, Iso.trans_hom, ap_comp, ap_toList_hom,
    tensorList.ap_ofMap_hom]
  rfl

@[simp]
theorem ap_reindex_hom (e : ι ≃ κ) (Y : κ → C) (x : ∀ i, Token (Y (e i))) :
    ap (reindex e Y).hom (pi x) =
      pi (e.piCongrLeft (fun j => Token (Y j)) x) := by
  rw [ap_hom_eq_iff, ap_reindex_inv]
  simp

/-- Reindex, incorporating isomorphisms on the factors. -/
def congr (e : ι ≃ κ) {X : ι → C} {Y : κ → C} (f : ∀ i, X i ≅ Y (e i)) :
    tensorPi X ≅ tensorPi Y :=
  mapIso f ≪≫ reindex e Y

@[simp]
theorem ap_congr_inv (e : ι ≃ κ) {X : ι → C} {Y : κ → C} (f : ∀ i, X i ≅ Y (e i))
    (y : ∀ j, Token (Y j)) :
    ap (congr e (Y := Y) f).inv (pi y) = pi (fun i => ap (f i).inv (y (e i))) := by
  simp [congr]

@[simp]
theorem ap_congr_hom (e : ι ≃ κ) {X : ι → C} {Y : κ → C} (f : ∀ i, X i ≅ Y (e i))
    (x : ∀ i, Token (X i)) :
    ap (congr e (Y := Y) f).hom (pi x) =
      pi (e.piCongrLeft (fun j => Token (Y j)) (fun i => ap (f i).hom (x i))) := by
  simp [congr]

/-- Tensor product over an empty type. -/
def empty [IsEmpty ι] (X : ι → C) : tensorPi X ≅ 𝟙_ C :=
  toList X [] (by simp) (by simp)

@[simp]
theorem ap_empty_hom [IsEmpty ι] (X : ι → C) (x : ∀ i, Token (X i)) :
    ap (empty X).hom (pi x) = unit :=
  ap_toList_hom X [] _ _ x

@[simp]
theorem ap_empty_inv [IsEmpty ι] (X : ι → C) :
    ap (empty X).inv unit = pi (fun i => isEmptyElim i) := by
  rw [ap_inv_eq_iff, ap_empty_hom]

/-- Tensor product over a singleton. -/
def singleton [Subsingleton ι] (i : ι) (X : ι → C) :
    tensorPi X ≅ X i :=
  toList X [i] (by simp) (fun j => List.mem_singleton.mpr (Subsingleton.elim j i)) ≪≫
    ρ_ _

@[simp]
theorem ap_singleton_hom [Subsingleton ι] (i : ι) (X : ι → C)
    (x : ∀ j, Token (X j)) :
    ap (singleton i X).hom (pi x) = x i := by
  erw [singleton, Iso.trans_hom, ap_comp, ap_toList_hom]
  exact ap_rightUnitor_hom _

@[simp]
theorem ap_singleton_inv [Subsingleton ι] (i : ι) (X : ι → C) (x : Token (X i)) :
    ap (singleton i X).inv x =
      pi (fun j => ap (eqToHom (congrArg X (Subsingleton.elim i j))) x) := by
  rw [ap_inv_eq_iff, ap_singleton_hom, eqToHom_refl, ap_id]

section

variable {J : ι → Type*} [∀ i, Finite (J i)]

/-- Group tensor factors indexed by a sigma type. -/
def sigma (X : (Σ i, J i) → C) :
    tensorPi X ≅ tensorPi (fun i => tensorPi (fun j => X ⟨i, j⟩)) :=
  let p (i : ι) := (indices (J i)).map (Sigma.mk i)
  toList X ((indices ι).flatMap p)
    (by
      apply List.nodup_flatMap.mpr
      refine ⟨fun i _ => indices_nodup.map (by intro a b h; simpa using h),
        List.Pairwise.imp ?_ indices_nodup⟩
      intro i j hij z hi hj
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
      obtain ⟨b, _, h⟩ := List.mem_map.mp hj
      exact hij (Sigma.mk.inj h.symm).1)
    (by
      rintro ⟨i, j⟩
      exact List.mem_flatMap.mpr ⟨i, mem_indices _, List.mem_map.mpr ⟨j, mem_indices _, rfl⟩⟩) ≪≫
  tensorList.flatMap X p (indices ι) ≪≫
  mapIso (fun i => tensorList.ofMap (Sigma.mk i) X (indices (J i)))

@[simp]
theorem ap_sigma_hom (X : (Σ i, J i) → C) (x : ∀ k, Token (X k)) :
    ap (sigma X).hom (pi x) = pi (fun i => pi (fun j => x ⟨i, j⟩)) := by
  erw [sigma, Iso.trans_hom, Iso.trans_hom, ap_comp, ap_toList_hom, ap_comp,
    tensorList.ap_flatMap_hom, mapIso_hom]
  erw [map, ap_tensorList_map]
  simp only [Token.pi]
  apply list_congr
  intro i _
  exact tensorList.ap_ofMap_hom _ _ _ _

@[simp]
theorem ap_sigma_inv (X : (Σ i, J i) → C) (x : ∀ i j, Token (X ⟨i, j⟩)) :
    ap (sigma X).inv (pi (fun i => pi (x i))) =
      Token.pi (A := X) (fun k => x k.1 k.2) := by
  rw [ap_inv_eq_iff, ap_sigma_hom]

end

/-- Group tensor factors indexed by a product. -/
def prod (X : ι × κ → C) :
    tensorPi X ≅ tensorPi (fun i => tensorPi (fun j => X (i, j))) :=
  (reindex (Equiv.sigmaEquivProd _ _) X).symm ≪≫ sigma _

@[simp]
theorem ap_prod_hom (X : ι × κ → C) (x : ∀ k, Token (X k)) :
    ap (prod X).hom (pi x) = pi (fun i => pi (fun j => x (i, j))) := by
  erw [prod, Iso.trans_hom, Iso.symm_hom, ap_comp, ap_reindex_inv, ap_sigma_hom]
  rfl

@[simp]
theorem ap_prod_inv (X : ι × κ → C) (x : ∀ i j, Token (X (i, j))) :
    ap (prod X).inv (pi (fun i => pi (x i))) =
      Token.pi (A := X) (fun k => x k.1 k.2) := by
  rw [ap_inv_eq_iff, ap_prod_hom]

/-- Tensor product over a sum. -/
def sum (X : ι ⊕ κ → C) :
    tensorPi X ≅ tensorPi (fun i => X (.inl i)) ⊗ tensorPi (fun j => X (.inr j)) :=
  toList X ((indices ι).map Sum.inl ++ (indices κ).map Sum.inr)
    (List.nodup_append.mpr ⟨indices_nodup.map Sum.inl_injective,
      indices_nodup.map Sum.inr_injective, by simp⟩)
    (by rintro (_|_) <;> simp) ≪≫
  tensorList.append X _ _ ≪≫
  tensorIso (tensorList.ofMap Sum.inl X (indices ι)) (tensorList.ofMap Sum.inr X (indices κ))

@[simp]
theorem ap_sum_hom (X : ι ⊕ κ → C) (x : ∀ i, Token (X i)) :
    ap (sum X).hom (pi x) =
      (Token.pi (fun i => x (.inl i))).tensor (pi (fun j => x (.inr j))) := by
  erw [sum, Iso.trans_hom, Iso.trans_hom, tensorIso_hom, ap_comp, ap_toList_hom, ap_comp,
    tensorList.ap_append_hom, ap_tensorHom, tensorList.ap_ofMap_hom, tensorList.ap_ofMap_hom]
  rfl

@[simp]
theorem ap_sum_inv (X : ι ⊕ κ → C) (x : ∀ i, Token (X (.inl i))) (y : ∀ j, Token (X (.inr j))) :
    ap (sum X).inv ((Token.pi x).tensor (pi y)) =
      Token.pi (A := X) (Sum.rec x y) := by
  rw [ap_inv_eq_iff, ap_sum_hom]

section

variable (p : ι → Prop)

open Classical in
/-- Split along a predicate. -/
def split (X : ι → C) :
    tensorPi X ≅
      tensorPi (fun i : {i // p i} => X i.1) ⊗ tensorPi (fun i : {i // ¬ p i} => X i.1) :=
  (reindex (Equiv.sumCompl p) X).symm ≪≫ sum _

@[simp]
theorem ap_split_hom (X : ι → C) (x : ∀ i, Token (X i)) :
    ap (split p X).hom (pi x) =
      (Token.pi (fun i : {i // p i} => x i.1)).tensor
        (Token.pi (fun i : {i // ¬ p i} => x i.1)) := by
  erw [split, Iso.trans_hom, Iso.symm_hom, ap_comp, ap_reindex_inv, ap_sum_hom]
  rfl

open Classical in
@[simp]
theorem ap_split_inv (X : ι → C)
    (x : ∀ i : {i // p i}, Token (X i.1))
    (y : ∀ i : {i // ¬ p i}, Token (X i.1)) :
    ap (split p X).inv ((Token.pi x).tensor (Token.pi y)) =
      Token.pi (A := X) (fun i => if h : p i then x ⟨i, h⟩ else y ⟨i, h⟩) := by
  rw [ap_inv_eq_iff, ap_split_hom]
  congr 2
  · funext i; simp [i.2]
  · funext i; simp [i.2]

end

section

variable (i : ι)

/-- Extract the factor at index `i`. -/
def extract (X : ι → C) :
    tensorPi X ≅ X i ⊗ tensorPi (fun j : {j // j ≠ i} => X j.1) :=
  split (· = i) X ≪≫ whiskerRightIso (singleton (⟨i, rfl⟩ : {j // j = i}) _) _

@[simp]
theorem ap_extract_hom (X : ι → C) (x : ∀ j, Token (X j)) :
    ap (extract i X).hom (pi x) =
      (x i).tensor (Token.pi (fun j : {j // j ≠ i} => x j.1)) := by
  simp [extract]

open Classical in
@[simp]
theorem ap_extract_inv (X : ι → C) (x : Token (X i))
    (y : ∀ j : {j // j ≠ i}, Token (X j.1)) :
    ap (extract i X).inv (x.tensor (Token.pi y)) =
      Token.pi (A := X) (fun j => if h : j = i then
        ap (eqToHom (congrArg X h.symm)) x else y ⟨j, h⟩) := by
  rw [ap_inv_eq_iff, ap_extract_hom]
  simp only [↓reduceDIte, eqToHom_refl, ap_id]
  congr 2
  funext j
  simp [j.2]

end

omit [Finite ι] in
private theorem exists_unit_list (s : List ι) :
    ∃ e : tensorList (fun _ => 𝟙_ C) s ≅ 𝟙_ C, ap e.hom (list (fun _ => unit) s) = unit := by
  induction s with
  | nil => exact ⟨Iso.refl _, ap_id _⟩
  | cons _ _ ih =>
    obtain ⟨e, he⟩ := ih
    simp only [tensorList, list]
    exact ⟨whiskerLeftIso _ e ≪≫ λ_ _, by simp [he]⟩

variable (ι C) in
/-- Tensor of units. -/
def unitIso : tensorPi (fun _ : ι => 𝟙_ C) ≅ 𝟙_ C :=
  (exists_unit_list (indices ι)).choose

@[simp]
theorem ap_unitIso_hom :
    ap (unitIso (C := C) (ι := ι)).hom (pi (fun _ => unit)) = unit :=
  (exists_unit_list (indices ι)).choose_spec

@[simp]
theorem ap_unitIso_inv :
    ap (unitIso (C := C) (ι := ι)).inv unit = pi (fun _ => unit) := by
  rw [ap_inv_eq_iff, ap_unitIso_hom]

section

variable (X Y : ι → C)

omit [Finite ι] in
private theorem exists_tensor_list (s : List ι) :
    ∃ e : tensorList (fun i => X i ⊗ Y i) s ≅ tensorList X s ⊗ tensorList Y s,
      ∀ (x : ∀ i, Token (X i)) (y : ∀ i, Token (Y i)),
        ap e.hom (list (fun i => (x i).tensor (y i)) s) =
          (list x s).tensor (list y s) := by
  induction s with
  | nil => exact ⟨(λ_ (𝟙_ C)).symm, fun _ _ => ap_leftUnitor_inv _⟩
  | cons _ _ ih =>
    obtain ⟨e, he⟩ := ih
    simp only [tensorList, list]
    exact ⟨whiskerLeftIso _ e ≪≫ { hom := tensorμ _ _ _ _, inv := tensorδ _ _ _ _ }, by simp [he]⟩

/-- Tensor the paired factors separately. -/
def distribute : tensorPi (fun i => X i ⊗ Y i) ≅ tensorPi X ⊗ tensorPi Y :=
  (exists_tensor_list X Y (indices ι)).choose

@[simp]
theorem ap_distribute_hom (x : ∀ i, Token (X i)) (y : ∀ i, Token (Y i)) :
    ap (distribute X Y).hom (pi (fun i => (x i).tensor (y i))) =
      (Token.pi x).tensor (pi y) :=
  (exists_tensor_list X Y (indices ι)).choose_spec x y

@[simp]
theorem ap_distribute_inv (x : ∀ i, Token (X i)) (y : ∀ i, Token (Y i)) :
    ap (distribute X Y).inv ((Token.pi x).tensor (pi y)) =
      pi (fun i => (x i).tensor (y i)) := by
  rw [ap_inv_eq_iff, ap_distribute_hom]

end

@[reassoc]
theorem distribute_naturality {X Y X' Y' : ι → C}
    (f : ∀ i, X i ⟶ X' i) (g : ∀ i, Y i ⟶ Y' i) :
    map (fun i => f i ⊗ₘ g i) ≫ (distribute X' Y').hom =
      (distribute X Y).hom ≫ (map f ⊗ₘ map g) := by
  token_ext
  intro x
  simp

@[reassoc]
theorem reindex_naturality (e : ι ≃ κ) {X Y : κ → C} (f : ∀ j, X j ⟶ Y j) :
    map (fun i => f (e i)) ≫ (reindex e Y).hom =
      (reindex e X).hom ≫ map f := by
  -- Use inverse directions so the indexing on tokens needs no transport.
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  token_ext
  intro x
  simp

@[reassoc]
theorem sigma_naturality {J : ι → Type*} [∀ i, Finite (J i)]
    {X Y : (Σ i, J i) → C} (f : ∀ k, X k ⟶ Y k) :
    map f ≫ (sigma Y).hom =
      (sigma X).hom ≫ map (fun i => map (fun j => f ⟨i, j⟩)) := by
  token_ext
  intro x
  simp

@[reassoc]
theorem prod_naturality {X Y : ι × κ → C} (f : ∀ k, X k ⟶ Y k) :
    map f ≫ (prod Y).hom =
      (prod X).hom ≫ map (fun i => map (fun j => f (i, j))) := by
  token_ext
  intro x
  simp

@[reassoc]
theorem sum_naturality {X Y : ι ⊕ κ → C} (f : ∀ k, X k ⟶ Y k) :
    map f ≫ (sum Y).hom =
      (sum X).hom ≫ (map (fun i => f (.inl i)) ⊗ₘ map (fun j => f (.inr j))) := by
  token_ext
  intro x
  simp

variable {X Y : ι → C}

@[reassoc]
theorem split_naturality (p : ι → Prop) (f : ∀ i, X i ⟶ Y i) :
    map f ≫ (split p Y).hom =
      (split p X).hom ≫ (map (fun i : {i // p i} => f i.1) ⊗ₘ
        map (fun i : {i // ¬ p i} => f i.1)) := by
  token_ext
  intro x
  simp

@[reassoc]
theorem extract_naturality (i : ι) (f : ∀ i, X i ⟶ Y i) :
    map f ≫ (extract i Y).hom =
      (extract i X).hom ≫ (f i ⊗ₘ map (fun j : {j // j ≠ i} => f j.1)) := by
  token_ext
  intro x
  simp

@[reassoc]
theorem singleton_naturality [Subsingleton ι] (i : ι) (f : ∀ i, X i ⟶ Y i) :
    map f ≫ (singleton i Y).hom =
      (singleton i X).hom ≫ f i := by
  token_ext
  intro x
  simp

@[reassoc]
theorem empty_naturality [IsEmpty ι] (f : ∀ i, X i ⟶ Y i) :
    map f ≫ (empty Y).hom = (empty X).hom := by
  token_ext
  intro x
  simp

end tensorPi
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
