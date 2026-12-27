module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The fast category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive Limits

namespace BSD.SharedCat

/-- The wide subcategory of morphisms of nonnegative delay. -/
@[ext]
structure Fast (C : Type*) [Category* C] [Preadditive C] [FDel C] where
  obj : C

namespace Fast

variable {C : Type*} [Category* C] [Preadditive C] [FDel C]
  {W X Y Z : Fast C}

def subgroup (X Y : Fast C) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := {f | Del 0 f}
  zero_mem' := Del.zero
  add_mem' := Del.add
  neg_mem' := Del.neg

/-- Morphisms in the fast category. -/
def Hom (X Y : Fast C) := ↥(subgroup X Y) deriving AddCommGroup

def Hom.f (g : Hom X Y) : X.obj ⟶ Y.obj := g.1

@[simp] lemma Hom.fast (g : Hom X Y) : Del 0 g.f := g.2

lemma Hom.ext {g h : Hom X Y} (e : g.f = h.f) : g = h := Subtype.ext e

instance : Category (Fast C) where
  Hom := Hom
  id X := ⟨_,Del.id X.obj⟩
  comp g h := ⟨_,g.fast.comp_zero h.fast⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

@[ext] lemma hom_ext {g h : X ⟶ Y} (e : g.f = h.f) : g = h := Hom.ext e

@[simp] lemma id_f : Hom.f (𝟙 X) = 𝟙 _ := rfl
@[simp] lemma comp_f (g : X ⟶ Y) (h : Y ⟶ Z) : (g ≫ h).f = g.f ≫ h.f := rfl

instance : Preadditive (Fast C) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (Hom _ _))
  add_comp _ _ _ _ _ _ := hom_ext (add_comp ..)
  comp_add _ _ _ _ _ _ := hom_ext (comp_add ..)

@[simp] lemma zero_f : (0 : X ⟶ Y).f = 0 := rfl
@[simp] lemma add_f (g h : X ⟶ Y) : (g + h).f = g.f + h.f := rfl
@[simp] lemma neg_f (g : X ⟶ Y) : (-g).f = -g.f := rfl
@[simp] lemma sub_f (g h : X ⟶ Y) : (g - h).f = g.f - h.f := rfl
@[simp] lemma zsmul_f (n : ℤ) (g : X ⟶ Y) : (n • g).f = n • g.f := rfl

@[simp] lemma sum_f {ι : Type*} (s : Finset ι) (g : ι → (X ⟶ Y)) :
    (∑ i ∈ s, g i).f = ∑ i ∈ s, (g i).f :=
  map_sum (subgroup X Y).subtype g s

def mkHom (f : X.obj ⟶ Y.obj) (h : Del 0 f) : X ⟶ Y := ⟨f,h⟩

@[simp] lemma mkHom_f (f : X.obj ⟶ Y.obj) (h : Del 0 f) : (mkHom f h).f = f := rfl

lemma eqToHom_f (h : X = Y) :
    (eqToHom h).f = eqToHom (congrArg obj h) := by subst h; rfl

variable (C) in
@[simps]
def forget : Fast C ⥤ C where
  obj := Fast.obj
  map := Hom.f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget C).Faithful where map_injective := hom_ext

instance : (forget C).Additive where map_add := by intros; rfl

instance [HasFastSplitting C] : IsIdempotentComplete (Fast C) where
  idempotents_split _ p hp := by
    let S := fastSplit (congrArg Hom.f hp) p.fast
    exact ⟨⟨S.obj⟩, ⟨_, S.ι_del⟩, ⟨_, S.π_del⟩, hom_ext S.ι_π, hom_ext S.π_ι⟩

section
variable {J : Type*} {F : J → Fast C} (S : FastSum fun j => (F j).obj)

def bicone : Bicone F where
  pt := ⟨S.obj⟩
  ι j := ⟨_,S.ι_del j⟩
  π j := ⟨_,S.π_del j⟩
  ι_π i j := by
    split
    · subst j; exact hom_ext (S.ι_π_self _)
    · exact hom_ext (S.ι_π_ne ‹_›)

def isBilimit [Finite J] : (bicone S).IsBilimit :=
  letI := Fintype.ofFinite J
  isBilimitOfTotal _ (hom_ext (by rw [sum_f]; exact S.total))

instance [HasFastSums C] : HasFiniteBiproducts (Fast C) :=
  ⟨fun _ => ⟨fun _ => HasBiproduct.mk ⟨_,isBilimit (fastSum _)⟩⟩⟩

end

variable {J : Type*} [Category* J]

/-- Lift a functor sending all maps to fast maps. -/
def lift (F : J ⥤ C) (h : ∀ ⦃i j⦄ (g : i ⟶ j), Del 0 (F.map g)) : J ⥤ Fast C where
  obj j := ⟨F.obj j⟩
  map g := ⟨_,h g⟩
  map_id _ := hom_ext (F.map_id _)
  map_comp _ _ := hom_ext (F.map_comp ..)

@[simp] lemma lift_obj (F : J ⥤ C) (h) (j) : ((lift F h).obj j).obj = F.obj j := rfl

@[simp] lemma lift_map (F : J ⥤ C) (h) {i j} (g : i ⟶ j) :
    ((lift F h).map g).f = F.map g := rfl

instance [Preadditive J] (F : J ⥤ C) [F.Additive] (h) : (lift F h).Additive where
  map_add := hom_ext (F.map_add ..)

variable {F G : J ⥤ Fast C}

def liftNatTrans (η : F ⋙ forget C ⟶ G ⋙ forget C) (h : ∀ i, Del 0 (η.app i)) :
    F ⟶ G where
  app i := ⟨_, h i⟩
  naturality _ _ _ := hom_ext (η.naturality _)

@[simp] lemma liftNatTrans_f (η : F ⋙ forget C ⟶ G ⋙ forget C) (h) (i) :
    ((liftNatTrans η h).app i).f = η.app i := rfl

def liftNatIso (e : F ⋙ forget C ≅ G ⋙ forget C)
    (h : ∀ i, Del 0 (e.hom.app i)) (k : ∀ i, Del 0 (e.inv.app i)) :
    F ≅ G where
  hom := liftNatTrans e.hom h
  inv := liftNatTrans e.inv k
  hom_inv_id := NatTrans.ext (funext fun i => hom_ext (e.hom_inv_id_app i))
  inv_hom_id := NatTrans.ext (funext fun i => hom_ext (e.inv_hom_id_app i))

@[simp] lemma liftNatIso_hom (e : F ⋙ forget C ≅ G ⋙ forget C) (h k) (i) :
    ((liftNatIso e h k).hom.app i).f = e.hom.app i := rfl

@[simp] lemma liftNatIso_inv (e : F ⋙ forget C ≅ G ⋙ forget C) (h k) (i) :
    ((liftNatIso e h k).inv.app i).f = e.inv.app i := rfl

variable {D : Type*} [Category* D] [Preadditive D] [FDel D]
variable (U : C ⥤ D) [PreservesDel U]

def map : Fast C ⥤ Fast D :=
  lift (forget C ⋙ U) (fun _ _ g => g.fast.map U)

@[simp] lemma map_obj : ((map U).obj X).obj = U.obj X.obj := rfl

@[simp] lemma map_f (g : X ⟶ Y) : ((map U).map g).f = U.map g.f := rfl

instance [U.Additive] : (map U).Additive := by unfold map; infer_instance

end Fast
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
