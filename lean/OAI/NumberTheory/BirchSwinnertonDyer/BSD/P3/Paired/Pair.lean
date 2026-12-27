module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Blocks

/-! # Category of paired complexes -/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

noncomputable section

namespace BSD.P3.Paired

variable {C : Type*} [Category C] [Preadditive C]
  {I : Type*} [AddCommGroup I] [One I] {R S T : I → C}
  {D : Type*} [Category D] [Preadditive D]

/-- Paired complex with lanes `R i` and differential `blocks`. -/
structure Pair (C : Type*) (I : Type*) [Category C] [Preadditive C]
    [AddCommGroup I] [One I] where
  R : I → C
  blocks : Blocks R
  isDiff : IsDiff blocks

namespace Pair

variable {X Y Z : Pair C I}

/-- Paired-complex map, acting diagonally. -/
structure Hom (X Y : Pair C I) where
  f : ∀ i, X.R i ⟶ Y.R i
  comm : Inter X.blocks Y.blocks f

lemma Hom.f_injective : Function.Injective (Hom.f (X := X) (Y := Y)) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

instance : Category (Pair C I) where
  Hom := Hom
  id X := ⟨_, Inter.id X.blocks⟩
  comp f g := ⟨_, f.comm.comp g.comm⟩
  id_comp f := Hom.f_injective (funext fun i ↦ Category.id_comp (f.f i))
  comp_id f := Hom.f_injective (funext fun i ↦ Category.comp_id (f.f i))
  assoc f g h := Hom.f_injective (funext fun i ↦ Category.assoc (f.f i) (g.f i) (h.f i))

@[ext]
lemma hom_ext {f g : X ⟶ Y} (h : ∀ i, f.f i = g.f i) : f = g :=
  Hom.f_injective (funext h)

@[simp] lemma id_f (X : Pair C I) (i : I) : (𝟙 X : X ⟶ X).f i = 𝟙 (X.R i) := rfl

@[simp]
lemma comp_f (f : X ⟶ Y) (g : Y ⟶ Z) (i : I) :
    (f ≫ g).f i = f.f i ≫ g.f i := rfl

/-! ### Additive and linear structure -/

instance : Zero (X ⟶ Y) := ⟨⟨_, Inter.zero _ _⟩⟩

instance : Add (X ⟶ Y) := ⟨fun f g ↦ ⟨_, f.comm.add g.comm⟩⟩

instance : Neg (X ⟶ Y) := ⟨fun f ↦ ⟨_, f.comm.neg⟩⟩

instance : Sub (X ⟶ Y) := ⟨fun f g ↦ ⟨_, f.comm.sub g.comm⟩⟩

variable {K : Type*} [Semiring K] [Linear K C]

instance : SMul K (X ⟶ Y) := ⟨fun r f ↦ ⟨_, f.comm.smul r⟩⟩

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup Hom.f Hom.f_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

section
variable (r : K) (f g : X ⟶ Y) (i : I)
@[simp] lemma zero_f : (0 : X ⟶ Y).f i = 0 := rfl
@[simp] lemma add_f : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma smul_f : (r • f).f i = r • f.f i := rfl
end

instance : Preadditive (Pair C I) where
  add_comp := by intros; ext; simp
  comp_add := by intros; ext; simp

instance : Module K (X ⟶ Y) where
  one_smul := by intros; ext; simp
  mul_smul := by intros; ext; simp [mul_smul]
  smul_zero := by intros; ext; simp
  smul_add := by intros; ext; simp
  add_smul := by intros; ext; simp [add_smul]
  zero_smul := by intros; ext; simp

instance : Linear K (Pair C I) where
  smul_comp := by intros; ext; simp
  comp_smul := by intros; ext; simp

variable (C) in
/-- Evaluation at a lane. -/
@[instance_reducible, simps]
def eval (i : I) : Pair C I ⥤ C where
  obj X := X.R i
  map f := f.f i

instance (i : I) : (eval C i).Additive where
  map_add := by intros; rfl

instance (i : I) : Functor.Linear K (eval C i) where
  map_smul := by intros; rfl

instance (f : X ⟶ Y) [IsIso f] (i : I) : IsIso (f.f i) :=
  inferInstanceAs (IsIso ((eval C i).map f))

lemma isIso_of_components (f : X ⟶ Y) [∀ i, IsIso (f.f i)] : IsIso f := by
  refine ⟨⟨⟨_, f.comm.inv⟩, ?_, ?_⟩⟩
  · exact hom_ext fun i ↦ IsIso.hom_inv_id (f.f i)
  · exact hom_ext fun i ↦ IsIso.inv_hom_id (f.f i)

@[simps]
def isoOfComponents (e : ∀ i, X.R i ≅ Y.R i)
    (h : Inter X.blocks Y.blocks (fun i ↦ (e i).hom)) : X ≅ Y where
  hom := ⟨_, h⟩
  inv := ⟨fun i ↦ (e i).inv, by simpa using h.inv⟩
  hom_inv_id := hom_ext fun i ↦ (e i).hom_inv_id
  inv_hom_id := hom_ext fun i ↦ (e i).inv_hom_id

/-! ### Mapping by an additive functor -/

variable (F : C ⥤ D) [F.Additive]

/-- Apply an additive functor to all lanes and blocks. -/
@[instance_reducible, simps R blocks]
def map (X : Pair C I) : Pair D I where
  R i := F.obj (X.R i)
  blocks := X.blocks.map F
  isDiff := X.isDiff.map _

@[simps]
def mapHom (f : X ⟶ Y) : X.map F ⟶ Y.map F :=
  ⟨_, f.comm.map F⟩

variable (I) in
@[instance_reducible]
def mapFunctor : Pair C I ⥤ Pair D I where
  obj X := X.map F
  map f := mapHom F f
  map_id := by intro; ext; simp
  map_comp := by intros; ext; simp

@[simp]
lemma mapFunctor_obj (X : Pair C I) : (mapFunctor I F).obj X = X.map F := rfl

@[simp]
lemma mapFunctor_map_f (f : X ⟶ Y) (i : I) : ((mapFunctor I F).map f).f i = F.map (f.f i) := rfl

instance : (mapFunctor I F).Additive where
  map_add := by intros; ext; simp

instance [Linear K D] [Functor.Linear K F] : Functor.Linear K (mapFunctor I F) where
  map_smul := by intros; ext; simp

instance [F.Faithful] : (mapFunctor I F).Faithful where
  map_injective h := by
    ext i
    apply F.map_injective
    simpa using congrArg (fun f ↦ Hom.f f i) h

instance [F.Full] [F.Faithful] : (mapFunctor I F).Full where
  map_surjective {X Y} f := by
    refine ⟨⟨fun i ↦ F.preimage (f.f i), ?_⟩, ?_⟩
    · apply (inter_map_iff F).mp
      simp only [Functor.map_preimage]
      exact f.comm
    · exact hom_ext fun i ↦ F.map_preimage (f.f i)

variable {F} {G : C ⥤ D} [G.Additive]

variable (I) in
@[simps]
def mapNatTrans (α : F ⟶ G) : mapFunctor I F ⟶ mapFunctor I G where
  app X := ⟨fun i ↦ α.app (X.R i), by
    constructor <;> intro <;> exact (α.naturality _).symm⟩
  naturality _ _ f := hom_ext fun i ↦ α.naturality (f.f i)

variable (I) in
@[simps]
def mapNatIso (α : F ≅ G) : mapFunctor I F ≅ mapFunctor I G where
  hom := mapNatTrans I α.hom
  inv := mapNatTrans I α.inv
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

-- `mapFunctor` respects identity and composition by definitional equality.
example : mapFunctor I (𝟭 C) = 𝟭 _ := rfl

example {E : Type*} [Category E] [Preadditive E] (F : C ⥤ D) (H : D ⥤ E)
    [F.Additive] [H.Additive] :
    mapFunctor I (F ⋙ H) = mapFunctor I F ⋙ mapFunctor I H := rfl

end Pair

end BSD.P3.Paired

end
end OAI.NumberTheory.BirchSwinnertonDyer
