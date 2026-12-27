module
public import OAI.NumberTheory.BirchSwinnertonDyer.Multi

/-!
Block operations on finite tensors.

* `tensorPi.take`: split off a block of factors.
* `tensorPi.byBlocks`, `.byTwo`: group by blocks.
* `Subobject.inflate`: cylinder on a block of factors.

Compatibility with composition, blockings and factor morphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSD.SharedCat

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
variable {ι κ τ σ : Type*} [Finite ι] [Finite κ] [Finite τ] [Finite σ]
variable {I : σ → Type*} [∀ i, Finite (I i)]

namespace BSD.SharedCat.tensorPi

open Token

/-- Remaining indices. -/
abbrev Rest (f : ι ↪ κ) := {j : κ // j ∉ Set.range f}

/-- Remaining factors. -/
abbrev rest (f : ι ↪ κ) (X : κ → C) := tensorPi (fun j : Rest f => X j.1)

/-- Group into two blocks. -/
def byTwo (e : (ι ⊕ κ) ≃ τ) (X : τ → C) :
    tensorPi X ≅
      tensorPi (fun i => X (e (.inl i))) ⊗ tensorPi (fun j => X (e (.inr j))) :=
  (reindex e X).symm ≪≫ sum _

@[simp]
lemma ap_byTwo_hom (e : (ι ⊕ κ) ≃ τ) (X : τ → C) (x : ∀ i, Token (X i)) :
    ap (byTwo e X).hom (pi x) =
      (Token.pi (fun i => x (e (.inl i)))).tensor (Token.pi (fun j => x (e (.inr j)))) := by
  simp [byTwo]

@[reassoc]
lemma byTwo_naturality (e : (ι ⊕ κ) ≃ τ) {X Y : τ → C} (g : ∀ i, X i ⟶ Y i) :
    map g ≫ (byTwo e Y).hom = (byTwo e X).hom ≫
      (map (fun i => g (e (.inl i))) ⊗ₘ map (fun j => g (e (.inr j)))) := by
  token_ext
  intro x
  simp

open Classical in
def withRest (f : ι ↪ κ) : ι ⊕ Rest f ≃ κ :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range f))

/-- Take a block of factors and split off the rest. -/
def take (f : ι ↪ κ) (X : κ → C) :
    tensorPi X ≅ tensorPi (fun i => X (f i)) ⊗ rest f X :=
  byTwo (withRest f) X

@[simp]
lemma ap_take_hom (f : ι ↪ κ) (X : κ → C) (x : ∀ i, Token (X i)) :
    ap (take f X).hom (pi x) =
      (Token.pi (fun i => x (f i))).tensor (Token.pi (fun j : Rest f => x j.1)) :=
  ap_byTwo_hom (withRest f) X x

@[reassoc]
lemma take_naturality (f : ι ↪ κ) {X Y : κ → C} (g : ∀ i, X i ⟶ Y i) :
    map g ≫ (take f Y).hom = (take f X).hom ≫
      (map (fun i => g (f i)) ⊗ₘ map (fun j : Rest f => g j.1)) :=
  byTwo_naturality (withRest f) g

/-- Group into many blocks. -/
def byBlocks (e : (Σ i, I i) ≃ τ) (X : τ → C) :
    tensorPi X ≅ tensorPi (fun i => tensorPi (fun j => X (e ⟨i,j⟩))) :=
  (reindex e X).symm ≪≫ sigma _

@[simp]
lemma ap_byBlocks_hom (e : (Σ i, I i) ≃ τ) (X : τ → C) (x : ∀ i, Token (X i)) :
    ap (byBlocks e X).hom (pi x) = pi (fun i => pi (fun j => x (e ⟨i,j⟩))) := by
  simp [byBlocks]

@[reassoc]
lemma byBlocks_naturality (e : (Σ i, I i) ≃ τ) {X Y : τ → C} (g : ∀ i, X i ⟶ Y i) :
    map g ≫ (byBlocks e Y).hom =
      (byBlocks e X).hom ≫ map (fun i => map (fun j => g (e ⟨i,j⟩))) := by
  token_ext
  intro x
  simp

/-- An alternative indexing of the rest. -/
def restEquiv (f : ι ↪ κ) (r : τ → κ) (inj : Function.Injective r)
    (cover : ∀ j, j ∈ Set.range f ∨ j ∈ Set.range r) (ne : ∀ i j, f i ≠ r j) :
    τ ≃ Rest f :=
  Equiv.ofBijective (fun j => ⟨r j, by rintro ⟨i,h⟩; exact ne i j h⟩) (by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h), fun j => ?_⟩
    obtain ⟨i,h⟩ := (cover j.1).resolve_left j.2
    exact ⟨i, Subtype.ext h⟩)

def restTrans (f : ι ↪ κ) (g : κ ↪ τ) : Rest f ⊕ Rest g ≃ Rest (f.trans g) :=
  restEquiv _ (Sum.elim (fun j => g j.1) Subtype.val)
    (Sum.elim_injective.mpr ⟨fun _ _ h => Subtype.ext (g.injective h), Subtype.val_injective,
      fun _ j h => j.2 ⟨_,h⟩⟩)
    (by
      intro k
      by_cases h : k ∈ Set.range g
      · obtain ⟨j,rfl⟩ := h
        by_cases h : j ∈ Set.range f
        · obtain ⟨i,rfl⟩ := h; exact Or.inl ⟨i,rfl⟩
        · exact Or.inr ⟨.inl ⟨j,h⟩,rfl⟩
      · exact Or.inr ⟨.inr ⟨k,h⟩,rfl⟩)
    (by
      rintro i (j|k) h
      · exact j.2 ⟨i,g.injective h⟩
      · exact k.2 ⟨f i,h⟩)

def restTransIso (f : ι ↪ κ) (g : κ ↪ τ) (X : τ → C) :
    rest (f.trans g) X ≅ rest f (fun i => X (g i)) ⊗ rest g X :=
  byTwo (restTrans f g) (fun i => X i.1)

lemma take_trans (f : ι ↪ κ) (g : κ ↪ τ) (X : τ → C) :
    (take g X).hom ≫ ((take f (fun i => X (g i))).hom ▷ _) ≫ (α_ _ _ _).hom =
      (take (f.trans g) X).hom ≫ (_ ◁ (restTransIso f g X).hom) := by
  token_ext
  intro x
  erw [ap_comp, ap_comp, ap_take_hom, ap_whiskerRight, ap_take_hom, ap_associator_hom]
  unfold restTransIso
  erw [ap_comp, ap_take_hom, ap_whiskerLeft, ap_byTwo_hom]
  rfl

def restBlock (e : (Σ i, I i) ≃ τ) (i : σ) :
    (Σ j : {j // j ≠ i}, I j.1) ≃ Rest ((Function.Embedding.sigmaMk i).trans e.toEmbedding) :=
  restEquiv _ (fun j => e ⟨j.1.1, j.2⟩)
    (by
      rintro ⟨⟨j,_⟩,_⟩ ⟨⟨k,_⟩,_⟩ h
      cases e.injective h
      rfl)
    (fun k => by
      obtain ⟨⟨j,a⟩,rfl⟩ := e.surjective k
      by_cases h : j = i
      · subst j; exact Or.inl ⟨a,rfl⟩
      · exact Or.inr ⟨⟨⟨j,h⟩,a⟩,rfl⟩)
    (fun _ j h => j.1.2 (congrArg Sigma.fst (e.injective h).symm))

def restBlockIso (e : (Σ i, I i) ≃ τ) (i : σ) (X : τ → C) :
    rest ((Function.Embedding.sigmaMk i).trans e.toEmbedding) X ≅
      tensorPi (fun j : {j // j ≠ i} => tensorPi (fun a => X (e ⟨j.1,a⟩))) :=
  byBlocks (restBlock e i) (fun j => X j.1)

lemma byBlocks_extract (e : (Σ i, I i) ≃ τ) (X : τ → C) (i : σ) :
    (byBlocks e X).hom ≫ (extract i _).hom =
      (take ((Function.Embedding.sigmaMk i).trans e.toEmbedding) X).hom ≫
        (_ ◁ (restBlockIso e i X).hom) := by
  token_ext
  intro x
  erw [ap_comp, ap_byBlocks_hom, ap_extract_hom]

  unfold restBlockIso
  erw [ap_comp, ap_take_hom, ap_whiskerLeft, ap_byBlocks_hom]
  rfl

def restInl (e : (ι ⊕ κ) ≃ τ) :
    κ ≃ Rest (Function.Embedding.inl.trans e.toEmbedding) :=
  restEquiv _ (fun j => e (.inr j)) (e.injective.comp Sum.inr_injective)
    (fun k => by
      obtain ⟨i|j,rfl⟩ := e.surjective k
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨j,rfl⟩)
    (fun _ _ h => by cases e.injective h)

def restInlIso (e : (ι ⊕ κ) ≃ τ) (X : τ → C) :
    rest (Function.Embedding.inl.trans e.toEmbedding) X ≅
      tensorPi (fun j => X (e (.inr j))) :=
  (reindex (restInl e) (fun j => X j.1)).symm

lemma byTwo_eq (e : (ι ⊕ κ) ≃ τ) (X : τ → C) :
    (byTwo e X).hom =
      (take (Function.Embedding.inl.trans e.toEmbedding) X).hom ≫
        (_ ◁ (restInlIso e X).hom) := by
  token_ext
  intro x
  unfold restInlIso
  erw [ap_byTwo_hom, ap_comp, ap_take_hom, ap_whiskerLeft, Iso.symm_hom, ap_reindex_inv]
  rfl

lemma byTwo_braiding (e : (ι ⊕ κ) ≃ τ) (X : τ → C) :
    (byTwo e X).hom ≫ (β_ _ _).hom = (byTwo ((Equiv.sumComm _ _).trans e) X).hom := by
  token_ext
  intro x
  erw [ap_comp, ap_byTwo_hom, ap_braiding_hom, ap_byTwo_hom]
  rfl

omit [Finite ι] [Finite κ] in
instance isEmpty_rest_equiv (e : ι ≃ κ) : IsEmpty (Rest e.toEmbedding) :=
  ⟨fun i => i.2 (e.surjective _)⟩

lemma take_equiv (e : ι ≃ κ) (X : κ → C) :
    (take e.toEmbedding X).hom ≫ (_ ◁ (empty _).hom) ≫ (ρ_ _).hom = (reindex e X).inv := by
  token_ext
  intro x
  erw [ap_comp, ap_comp, ap_take_hom, ap_whiskerLeft, ap_empty_hom, ap_rightUnitor_hom,
    ap_reindex_inv]
  rfl

end BSD.SharedCat.tensorPi

variable [Abelian C]

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject

/-- Inflate from an indexed block of factors, with the rest spectators. -/
def inflate (f : ι ↪ κ) (X : κ → C) (A : Subobject (tensorPi (fun i => X (f i)))) :
    Subobject (tensorPi X) :=
  (A.tensor ⊤).push (tensorPi.take f X).inv

lemma push_inflate_take (f : ι ↪ κ) (X : κ → C) (A) :
    push (tensorPi.take f X).hom (inflate f X A) = A.tensor ⊤ := by
  rw [inflate, ← push_comp, Iso.inv_hom_id, push_id]

@[simp]
lemma inflate_top (f : ι ↪ κ) (X : κ → C) : inflate f X ⊤ = ⊤ := by
  rw [inflate, tensor_top_top, push_top, image_eq_top_iff]
  infer_instance

lemma inflate_mono (f : ι ↪ κ) (X : κ → C) : Monotone (inflate f X) :=
  fun _ _ h => push_mono _ (tensor_mono h le_rfl)

lemma inflate_inf [TensorExact C] (f : ι ↪ κ) (X : κ → C) (A B) :
    inflate f X (A ⊓ B) = inflate f X A ⊓ inflate f X B := by
  simp only [inflate, inf_tensor, push_inf]

section Right
variable [TensorRightExact C]

@[simp] lemma inflate_bot (f : ι ↪ κ) (X : κ → C) :
    inflate f X ⊥ = ⊥ := by rw [inflate, bot_tensor, push_bot]

lemma inflate_sup (f : ι ↪ κ) (X : κ → C) (A B) :
    inflate f X (A ⊔ B) = inflate f X A ⊔ inflate f X B := by
  simp only [inflate, sup_tensor, push_sup]

lemma push_inflate_take_post (f : ι ↪ κ) (X : κ → C) (A) {R : C}
    (g : tensorPi.rest f X ⟶ R) [Epi g] :
    push ((tensorPi.take f X).hom ≫ (_ ◁ g)) (inflate f X A) = A.tensor ⊤ := by
  rw [push_comp, push_inflate_take, push_tensor_whiskerLeft, push_top,
    image_eq_top_iff.mpr (by infer_instance)]

lemma inflate_equiv (e : ι ≃ κ) (X : κ → C) (A) :
    inflate e.toEmbedding X A = push (tensorPi.reindex e X).hom A := by
  apply push_injective (tensorPi.reindex e X).inv
  rw [← push_comp, Iso.hom_inv_id, push_id]
  rw [← tensorPi.take_equiv, ← Category.assoc, push_comp, push_inflate_take_post]
  exact push_tensor_top_rightUnitor _

@[simp] lemma inflate_refl (X : ι → C) (A : Subobject (tensorPi X)) :
    inflate (.refl _) X A = A := by
  refine (inflate_equiv (Equiv.refl _) X A).trans ?_
  have h : (tensorPi.reindex (Equiv.refl _) X).hom = 𝟙 (tensorPi X) := by
    token_ext
    intro x
    erw [Token.ap_hom_eq_iff, Token.ap_id, tensorPi.ap_reindex_inv]
    rfl
  rw [h]
  exact push_id _

lemma inflate_trans (f : ι ↪ κ) (g : κ ↪ τ) (X : τ → C) (A) :
    inflate (f.trans g) X A = inflate g X (inflate f (fun j => X (g j)) A) := by
  apply push_injective ((tensorPi.take (f.trans g) X).hom ≫
    (_ ◁ (tensorPi.restTransIso f g X).hom))
  rw [push_inflate_take_post, ← tensorPi.take_trans]
  let A' : Subobject (tensorPi (fun i => X (g (f i)))) := A
  suffices push ((tensorPi.take g X).hom ≫
        ((tensorPi.take f (fun i => X (g i))).hom ▷ _) ≫ (α_ _ _ _).hom)
      (inflate g X (inflate f (fun i => X (g i)) A')) = A'.tensor ⊤ from this.symm
  rw [push_comp, push_inflate_take, push_comp, push_tensor_whiskerRight,
    push_inflate_take, push_tensor_associator, tensor_top_top]

lemma push_inflate_byBlocks (e : (Σ i, I i) ≃ τ) (X : τ → C) (i : σ) (A) :
    push (tensorPi.byBlocks e X).hom
        (inflate ((Function.Embedding.sigmaMk i).trans e.toEmbedding) X A) =
      cylinder _ i A := by
  apply push_injective (tensorPi.extract i _).hom
  rw [← push_comp, tensorPi.byBlocks_extract, push_cylinder_extract]
  exact push_inflate_take_post ..

lemma push_inflate_byTwo_inl (e : (ι ⊕ κ) ≃ τ) (X : τ → C)
    (A : Subobject (tensorPi (fun i => X (e (.inl i))))) :
    push (tensorPi.byTwo e X).hom (inflate (Function.Embedding.inl.trans e.toEmbedding) X A)
      = A.tensor ⊤ := by
  rw [tensorPi.byTwo_eq]
  exact push_inflate_take_post ..

lemma push_inflate_byTwo_inr (e : (ι ⊕ κ) ≃ τ) (X : τ → C)
    (B : Subobject (tensorPi (fun i => X (e (.inr i))))) :
    push (tensorPi.byTwo e X).hom (inflate (Function.Embedding.inr.trans e.toEmbedding) X B)
      = Subobject.tensor ⊤ B := by
  apply push_injective (β_ _ _).hom
  rw [← push_comp, tensorPi.byTwo_braiding, push_tensor_braiding]
  exact push_inflate_byTwo_inl ((Equiv.sumComm _ _).trans e) X B

lemma push_tensorAll_take (f : ι ↪ κ) {X : κ → C} (A : ∀ i, Subobject (X i)) :
    push (tensorPi.take f X).hom (tensorAll A) =
      (tensorAll (fun i => A (f i))).tensor (tensorAll (fun j : tensorPi.Rest f => A j.1)) := by
  rw [tensorAll_def, ← image_comp, tensorPi.take_naturality, image_comp_epi, ← tensor_image]
  rfl

lemma inflate_tensorAll (f : ι ↪ κ) {X : κ → C} (A : ∀ i, Subobject (X i))
    (h : ∀ j ∉ Set.range f, A j = ⊤) :
    inflate f X (tensorAll (fun i => A (f i))) = tensorAll A := by
  apply push_injective (tensorPi.take f X).hom
  rw [push_inflate_take, push_tensorAll_take,
    funext (fun j : tensorPi.Rest f => h j j.2), tensorAll_top]

lemma inflate_cylinder (f : ι ↪ κ) (X : κ → C) (i : ι) (A) :
    inflate f X (cylinder (fun j => X (f j)) i A) = cylinder X (f i) A := by
  classical
  let B := Function.update (fun j => (⊤ : Subobject (X j))) (f i) A
  rw [cylinder_eq i A (fun j => B (f j)) (by simp [B])
    (fun j h => by simp [B, f.injective.ne h]), inflate_tensorAll]
  · rfl
  · intro j h
    exact Function.update_of_ne (fun e => h ⟨_, e.symm⟩) ..

lemma inflate_singleton [Subsingleton ι] (f : ι ↪ κ) (X : κ → C) (i : ι) (A) :
    inflate f X A =
      cylinder X (f i) (push (tensorPi.singleton i (fun j => X (f j))).hom A) := by
  classical
  rw [← inflate_cylinder]
  congr 1
  apply push_injective (tensorPi.singleton i (fun j => X (f j))).hom
  rw [cylinder_def, push_tensorAll_singleton, Function.update_self]

end Right

section Exact
variable [TensorExact C]

lemma push_inflate (f : ι ↪ κ) {X Y : κ → C} (g : ∀ i, X i ⟶ Y i) (A) :
    push (tensorPi.map g) (inflate f X A) =
      imageSubobject (tensorPi.map g) ⊓
        inflate f Y (A.push (tensorPi.map (fun i => g (f i)))) := by
  apply push_injective (tensorPi.take f Y).hom
  rw [← push_comp, push_inf, ← image_comp, tensorPi.take_naturality, image_comp_epi,
    push_comp, push_inflate_take, push_inflate_take, push_tensor, push_top, ← tensor_image,
    ← tensor_inf_inf, inf_top_eq, inf_eq_right.mpr]

  exact push_le_image ..

lemma pull_inflate_mono (f : ι ↪ κ) {X Y : κ → C} (g : ∀ i, X i ⟶ Y i)
    [∀ i, Mono (g i)] (A) :
    pull (tensorPi.map g) (inflate f Y A) =
      inflate f X (A.pull (tensorPi.map (fun i => g (f i)))) := by
  rw [inflate, ← pull_iso, ← pull_comp, tensorPi.take_naturality, pull_comp,
    pull_tensor_mono, pull_top, inflate, pull_iso]

lemma push_inter_byTwo (e : (ι ⊕ κ) ≃ τ) (X : τ → C)
    (A : Subobject (tensorPi (fun i => X (e (.inl i)))))
    (B : Subobject (tensorPi (fun j => X (e (.inr j))))) :
    push (tensorPi.byTwo e X).hom
      (inflate (Function.Embedding.inl.trans e.toEmbedding) X A ⊓
        inflate (Function.Embedding.inr.trans e.toEmbedding) X B) =
      A.tensor B := by
  rw [push_inf, push_inflate_byTwo_inl, push_inflate_byTwo_inr, ← tensor_eq_inf]

lemma push_inter_byBlocks [SubobjectComplete C]
    (e : (Σ i, I i) ≃ τ) (X : τ → C)
    (A : ∀ i, Subobject (tensorPi (fun j => X (e ⟨i,j⟩)))) :
    push (tensorPi.byBlocks e X).hom
      (⨅ i, inflate ((Function.Embedding.sigmaMk i).trans e.toEmbedding) X (A i)) =
      tensorAll A := by
  rw [push_iso, pull_iInf, tensorAll_eq_iInf]
  refine iInf_congr fun i => ?_
  rw [← push_iso]
  exact push_inflate_byBlocks ..

end Exact

end CategoryTheory.Subobject

end OAI.NumberTheory.BirchSwinnertonDyer
