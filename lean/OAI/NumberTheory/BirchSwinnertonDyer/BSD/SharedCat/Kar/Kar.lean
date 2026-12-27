module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Extending additive functors over idempotent completions

API supplementing `functorExtension` and `functorExtension₂`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Idempotents

namespace BSD.SharedCat.Kar

variable {C D : Type*} [Category* C] [Category* D]

/-! ## Splitting in an idempotent complete category -/

section

variable [IsIdempotentComplete C]

/-- Split idempotents. -/
@[instance_reducible]
def split (C : Type*) [Category* C] [IsIdempotentComplete C] : Karoubi C ⥤ C :=
  (toKaroubiEquivalence C).inverse

/-- Inclusion of the summand. -/
def i (X : Karoubi C) : (split C).obj X ⟶ X.X :=
  ((toKaroubiEquivalence C).counitIso.hom.app X).f

/-- Projection to the summand. -/
def p (X : Karoubi C) : X.X ⟶ (split C).obj X :=
  ((toKaroubiEquivalence C).counitIso.inv.app X).f

@[reassoc (attr := simp)] theorem i_p (X : Karoubi C) : i X ≫ p X = 𝟙 _ :=
  congrArg Karoubi.Hom.f ((toKaroubiEquivalence C).counitIso.app X).hom_inv_id

@[reassoc (attr := simp)] theorem p_i (X : Karoubi C) : p X ≫ i X = X.p :=
  congrArg Karoubi.Hom.f ((toKaroubiEquivalence C).counitIso.app X).inv_hom_id

instance [Preadditive C] : (split C).Additive := by unfold split; infer_instance

@[reassoc] theorem map_i {X Y : Karoubi C} (f : X ⟶ Y) :
    (split C).map f ≫ i Y = i X ≫ f.f :=
  congrArg Karoubi.Hom.f ((toKaroubiEquivalence C).counitIso.hom.naturality f)

@[reassoc] theorem p_map {X Y : Karoubi C} (f : X ⟶ Y) :
    p X ≫ (split C).map f = f.f ≫ p Y :=
  congrArg Karoubi.Hom.f ((toKaroubiEquivalence C).counitIso.inv.naturality f).symm

end

/-! ## Extensions on both sides -/

/-- Extend to idempotent completions. -/
@[instance_reducible]
def map (F : C ⥤ D) : Karoubi C ⥤ Karoubi D :=
  (functorExtension₂ C D).obj F

variable (F : C ⥤ D)

@[simp] theorem map_X (X : Karoubi C) : ((map F).obj X).X = F.obj X.X := rfl

@[simp] theorem map_p (X : Karoubi C) : ((map F).obj X).p = F.map X.p := rfl

@[simp] theorem map_f {X Y : Karoubi C} (f : X ⟶ Y) :
    ((map F).map f).f = F.map f.f := rfl

instance [Preadditive C] [Preadditive D] [F.Additive] : (map F).Additive where
  map_add := by
    intro X Y f g
    exact Karoubi.hom_ext _ _ (F.map_add (f := f.f) (g := g.f))

theorem map_id : map (𝟭 C) = 𝟭 _ := rfl

theorem map_comp {E : Type*} [Category* E] (G : D ⥤ E) :
    map (F ⋙ G) = map F ⋙ map G := rfl

/-- Commutation with inclusion into Karoubi. -/
def toMapIso : toKaroubi C ⋙ map F ≅ F ⋙ toKaroubi D :=
  (functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F

@[simp] theorem toMapIso_hom (X : C) : ((toMapIso F).hom.app X).f = 𝟙 _ := rfl

@[simp] theorem toMapIso_inv (X : C) : ((toMapIso F).inv.app X).f = 𝟙 _ := rfl

variable {F} {G H : C ⥤ D}

/-- Extension of a natural transformation. -/
def mapNat (f : F ⟶ G) : map F ⟶ map G :=
  (functorExtension₂ C D).map f

@[simp] theorem mapNat_f (f : F ⟶ G) (X : Karoubi C) :
    ((mapNat f).app X).f = F.map X.p ≫ f.app X.X := rfl

@[simp] theorem mapNat_id : mapNat (𝟙 F) = 𝟙 _ :=
  (functorExtension₂ C D).map_id _

@[simp] theorem mapNat_comp (f : F ⟶ G) (g : G ⟶ H) :
    mapNat (f ≫ g) = mapNat f ≫ mapNat g :=
  (functorExtension₂ C D).map_comp _ _

/-! ## Extensions into an idempotent complete category -/

variable [IsIdempotentComplete D] (F)

/-- Extension to idempotent completion. -/
@[instance_reducible]
def extend : Karoubi C ⥤ D := map F ⋙ split D

theorem extend_eq : extend F = (functorExtension C D).obj F := rfl

instance [Preadditive C] [Preadditive D] [F.Additive] : (extend F).Additive := by
  unfold extend
  infer_instance

/-- Inclusion map for the extension. -/
def inc (X : Karoubi C) : (extend F).obj X ⟶ F.obj X.X := i ((map F).obj X)

/-- Projection map for the extension. -/
def proj (X : Karoubi C) : F.obj X.X ⟶ (extend F).obj X := p ((map F).obj X)

@[reassoc (attr := simp)]
theorem inc_proj (X : Karoubi C) : inc F X ≫ proj F X = 𝟙 _ :=
  i_p ((map F).obj X)

@[reassoc (attr := simp)]
theorem proj_inc (X : Karoubi C) : proj F X ≫ inc F X = F.map X.p :=
  p_i ((map F).obj X)

@[reassoc (attr := simp)]
theorem inc_p (X : Karoubi C) : inc F X ≫ F.map X.p = inc F X := by
  rw [← proj_inc, inc_proj_assoc]

@[reassoc (attr := simp)]
theorem p_proj (X : Karoubi C) : F.map X.p ≫ proj F X = proj F X := by
  rw [← proj_inc, Category.assoc, inc_proj, Category.comp_id]

instance (X : Karoubi C) : Mono (inc F X) :=
  mono_of_mono_fac (inc_proj F X)

instance (X : Karoubi C) : Epi (proj F X) :=
  epi_of_epi_fac (inc_proj F X)

@[reassoc] theorem map_inc {X Y : Karoubi C} (f : X ⟶ Y) :
    (extend F).map f ≫ inc F Y = inc F X ≫ F.map f.f :=
  map_i ((map F).map f)

@[reassoc] theorem proj_map {X Y : Karoubi C} (f : X ⟶ Y) :
    proj F X ≫ (extend F).map f = F.map f.f ≫ proj F Y :=
  p_map ((map F).map f)

/-- Extension restricted along the inclusion. -/
def extendIso : toKaroubi C ⋙ extend F ≅ F where
  hom := {
    app X := inc F ((toKaroubi C).obj X)
    naturality _ _ f := map_inc F ((toKaroubi C).map f) }
  inv := {
    app X := proj F ((toKaroubi C).obj X)
    naturality _ _ f := (proj_map F ((toKaroubi C).map f)).symm }
  hom_inv_id := by
    ext X
    exact inc_proj F _
  inv_hom_id := by
    ext X
    exact (proj_inc F ((toKaroubi C).obj X)).trans (F.map_id X)

@[simp] theorem extendIso_hom (X : C) :
    (extendIso F).hom.app X = inc F ((toKaroubi C).obj X) := rfl

@[simp] theorem extendIso_inv (X : C) :
    (extendIso F).inv.app X = proj F ((toKaroubi C).obj X) := rfl

variable {F}

/-- Extend a natural transformation. -/
def extendNat (η : F ⟶ G) : extend F ⟶ extend G :=
  (functorExtension C D).map η

@[simp] theorem extendNat_id : extendNat (𝟙 F) = 𝟙 _ :=
  (functorExtension C D).map_id _

@[simp] theorem extendNat_comp (η : F ⟶ G) (θ : G ⟶ H) :
    extendNat (η ≫ θ) = extendNat η ≫ extendNat θ :=
  (functorExtension C D).map_comp _ _

@[reassoc] theorem extendNat_inc (η : F ⟶ G) (X : Karoubi C) :
    (extendNat η).app X ≫ inc G X = inc F X ≫ η.app X.X :=
  calc
    _ = inc F X ≫ F.map X.p ≫ η.app X.X :=
      map_i ((mapNat η).app X)
    _ = _ := by rw [inc_p_assoc]

@[reassoc] theorem proj_extendNat (η : F ⟶ G) (X : Karoubi C) :
    proj F X ≫ (extendNat η).app X = η.app X.X ≫ proj G X :=
  calc
    _ = (F.map X.p ≫ η.app X.X) ≫ proj G X :=
      p_map ((mapNat η).app X)
    _ = _ := by rw [η.naturality, Category.assoc, p_proj]

end BSD.SharedCat.Kar

end OAI.NumberTheory.BirchSwinnertonDyer
