module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Biadditive functors
A small interface for biadditive functors and associativity data.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits Preadditive

namespace BSD.SharedCat

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Preadditive A] [Preadditive B] [Preadditive C]

variable (A B C) in
structure BiAdd where
  obj : A → B → C
  map : ∀ {x x' y y'}, (x ⟶ x') → (y ⟶ y') → (obj x y ⟶ obj x' y')
  map_id : ∀ x y, map (𝟙 x) (𝟙 y) = 𝟙 (obj x y)
  map_comp : ∀ {x x' x'' y y' y''} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y') (g' : y' ⟶ y''),
    map (f ≫ f') (g ≫ g') = map f g ≫ map f' g'
  map_add₁ : ∀ {x x' y y'} (f f' : x ⟶ x') (g : y ⟶ y'), map (f + f') g = map f g + map f' g
  map_add₂ : ∀ {x x' y y'} (f : x ⟶ x') (g g' : y ⟶ y'), map f (g + g') = map f g + map f g'

namespace BiAdd

attribute [simp] map_id

variable (F : BiAdd A B C)

@[reassoc]
lemma comp_map {x x' x'' y y' y''} (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    F.map f g ≫ F.map f' g' = F.map (f ≫ f') (g ≫ g') := (F.map_comp ..).symm

@[simps]
def flip : BiAdd B A C where
  obj y x := F.obj x y
  map g f := F.map f g
  map_id y x := F.map_id x y
  map_comp _ _ _ _ := F.map_comp ..
  map_add₁ _ _ _ := F.map_add₂ ..
  map_add₂ _ _ _ := F.map_add₁ ..

variable {x x' : A} {y y' : B}

def mapAdd₁ (g : y ⟶ y') : (x ⟶ x') →+ (F.obj x y ⟶ F.obj x' y') :=
  AddMonoidHom.mk' (fun f ↦ F.map f g) (fun f f' ↦ F.map_add₁ f f' g)

def mapAdd₂ (f : x ⟶ x') : (y ⟶ y') →+ (F.obj x y ⟶ F.obj x' y') :=
  AddMonoidHom.mk' _ (F.map_add₂ f)

@[simp]
lemma map_zero₁ (g : y ⟶ y') : F.map (0 : x ⟶ x') g = 0 := (F.mapAdd₁ g).map_zero

@[simp]
lemma map_zero₂ (f : x ⟶ x') : F.map f (0 : y ⟶ y') = 0 := (F.mapAdd₂ f).map_zero

lemma map_zsmul₁ (n : ℤ) (f : x ⟶ x') (g : y ⟶ y') :
    F.map (n • f) g = n • F.map f g := map_zsmul (F.mapAdd₁ g) ..

lemma map_zsmul₂ (f : x ⟶ x') (n : ℤ) (g : y ⟶ y') :
    F.map f (n • g) = n • F.map f g := map_zsmul (F.mapAdd₂ f) ..

@[simps]
def iso (f : x ≅ x') (g : y ≅ y') : F.obj x y ≅ F.obj x' y' where
  hom := F.map f.hom g.hom
  inv := F.map f.inv g.inv
  hom_inv_id := by simp [comp_map]
  inv_hom_id := by simp [comp_map]

@[simps]
abbrev left (x : A) : B ⥤ C where
  obj := F.obj x
  map := F.map (𝟙 x)
  map_id _ := F.map_id ..
  map_comp _ _ := by simp [comp_map]

instance (x : A) : (F.left x).Additive where
  map_add := F.map_add₂ (𝟙 x) _ _

@[simps!]
abbrev right (y : B) : A ⥤ C := F.flip.left y

instance (y : B) : (F.right y).Additive where
  map_add := F.map_add₁ ..

lemma isZero₁ (h : IsZero x) (y : B) : IsZero (F.obj x y) := (F.right y).map_isZero h
lemma isZero₂ (x : A) (h : IsZero y) : IsZero (F.obj x y) := (F.left x).map_isZero h

@[simps]
abbrev toFunctor : A ⥤ B ⥤ C where
  obj := F.left
  map f :=
    { app := fun y ↦ F.map f (𝟙 y)
      naturality := by simp [comp_map] }
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [comp_map]

instance (x : A) : (F.toFunctor.obj x).Additive := inferInstanceAs (F.left x).Additive
instance : F.toFunctor.Additive where
  map_add := by intros; ext; simp [map_add₁]

@[simps]
def ofFunctor (G : A ⥤ B ⥤ C) [G.Additive] [∀ a, (G.obj a).Additive] : BiAdd A B C where
  obj x y := (G.obj x).obj y
  map f g := (G.map f).app _ ≫ (G.obj _).map g
  map_id _ _ := by simp
  map_comp _ _ _ _ := by simp
  map_add₁ _ _ _ := by simp
  map_add₂ _ _ _ := by simp

variable {A' B' C' : Type*} [Category* A'] [Category* B'] [Category* C']
  [Preadditive A'] [Preadditive B'] [Preadditive C']

/-- Compatibility of a triple of functors with biadditive operations. -/
structure Compare (G : BiAdd A' B' C') (P : A ⥤ A') (Q : B ⥤ B') (R : C ⥤ C') where
  app : ∀ x y, G.obj (P.obj x) (Q.obj y) ≅ R.obj (F.obj x y)
  naturality : ∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y'),
    G.map (P.map f) (Q.map g) ≫ (app x' y').hom =
      (app x y).hom ≫ R.map (F.map f g)

/-- Associativity constraint for a diagram of biadditive operations
(first: A,B → C, second: B,A' → B', left: C,A' → C', right: A,B' → C'). -/
structure Assoc (G : BiAdd B A' B') (H : BiAdd C A' C') (K : BiAdd A B' C') where
  app : ∀ x y z, H.obj (F.obj x y) z ≅ K.obj x (G.obj y z)
  naturality : ∀ {x x' y y' z z'} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z'),
    H.map (F.map f g) h ≫ (app x' y' z').hom =
      (app x y z).hom ≫ K.map f (G.map g h)

attribute [reassoc] Compare.naturality Assoc.naturality

end BiAdd
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
