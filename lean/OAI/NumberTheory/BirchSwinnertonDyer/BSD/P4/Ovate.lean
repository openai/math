module
import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Group.Subgroup.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kar.Kar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory Idempotents Limits SharedCat

universe h
variable {A C : Type*} [Category.{h} A] [Category* C]

structure Ovate (F : A ⥤ C) where
  carrier : C
  bulb : A
  i : carrier ⟶ F.obj bulb
  r : F.obj bulb ⟶ carrier
  ir : i ≫ r = 𝟙 _
  takes : ∃ e, F.map e = r ≫ i

namespace Ovate

variable {F : A ⥤ C} (X Y Z : Ovate F)

attribute [reassoc (attr := simp)] ir

def Bears (g : X.carrier ⟶ Y.carrier) : Prop :=
  ∃ f, F.map f = X.r ≫ g ≫ Y.i

instance : Small.{h} {g // X.Bears Y g} :=
  small_of_injective (f := fun g => g.property.choose) <| by
    intro g g' e
    apply Subtype.ext
    simpa [g.property.choose_spec, g'.property.choose_spec] using
      congrArg (fun f => X.i ≫ F.map f ≫ Y.r) e

instance : Quiver (Ovate F) :=
  ⟨fun X Y => Shrink.{h} {g // X.Bears Y g}⟩

def arrowEquiv : (X ⟶ Y) ≃ {g // X.Bears Y g} :=
  (equivShrink _).symm

def send (g) (w : X.Bears Y g) : X ⟶ Y :=
  (arrowEquiv X Y).symm ⟨g, w⟩

variable {X Y Z}

def read (a : X ⟶ Y) :=
  (arrowEquiv _ _ a).val

lemma bears (a : X ⟶ Y) : X.Bears Y (read a) :=
  (arrowEquiv _ _ a).property

@[simp] lemma read_send (g) (w : X.Bears Y g) :
    read (send X Y g w) = g := by simp [read, send]

lemma ext {a b : X ⟶ Y} (e : read a = read b) : a = b :=
  (arrowEquiv X Y).injective (Subtype.ext e)

instance : CategoryStruct (Ovate F) where
  id X := send X X (𝟙 _) (by simpa [Bears] using X.takes)
  comp a b := send _ _ (read a ≫ read b) (by
    obtain ⟨f, hf⟩ := bears a
    obtain ⟨g, hg⟩ := bears b
    exact ⟨f ≫ g, by rw [F.map_comp, hf, hg]; simp⟩)

@[simp] lemma read_id : read (𝟙 X) = 𝟙 _ := read_send ..

@[simp] lemma read_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    read (a ≫ b) = read a ≫ read b := read_send ..

instance : Category (Ovate F) where
  comp_id _ := ext (by simp)
  id_comp _ := ext (by simp)
  assoc _ _ _ := ext (by simp)

@[instance_reducible]
def sense (F : A ⥤ C) : Ovate F ⥤ C where
  obj := carrier
  map := read

instance : (sense F).Faithful where
  map_injective := ext

section Add

variable [Preadditive A] [Preadditive C] [F.Additive]

def pool (X Y : Ovate F) : AddSubgroup (X.carrier ⟶ Y.carrier) where
  carrier := {g | X.Bears Y g}
  add_mem' := by
    rintro g g' ⟨f,hf⟩ ⟨f',hf'⟩
    exact ⟨f + f', by rw [F.map_add, hf, hf', Preadditive.add_comp, Preadditive.comp_add]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro g ⟨f,hf⟩
    exact ⟨-f, by simp [hf]⟩

def band (X Y : Ovate F) : (X ⟶ Y) ≃ pool X Y := arrowEquiv _ _

instance group (X Y : Ovate F) : AddCommGroup (X ⟶ Y) :=
  (band X Y).addCommGroup

@[simp] lemma read_add (a b : X ⟶ Y) :
    read (a+b) = read a + read b :=
  read_send ..

instance : Preadditive (Ovate F) where
  add_comp _ _ _ _ _ _ := ext (by simp [Preadditive.add_comp])
  comp_add _ _ _ _ _ _ := ext (by simp [Preadditive.comp_add])

instance : (sense F).Additive where
  map_add := read_add ..

end Add

@[instance_reducible]
def bud (F : A ⥤ C) (x : A) : Ovate F :=
  ⟨_, x, 𝟙 _, 𝟙 _, by simp, 𝟙 _, by simp⟩

@[simp] lemma bears_bud (x y : A) (g) :
    (bud F x).Bears (bud F y) g ↔ ∃ f, F.map f = g := by
  simp [bud, Bears]

@[instance_reducible]
def stem (F : A ⥤ C) : A ⥤ Ovate F where
  obj := bud F
  map f := send _ _ (F.map f) ((bears_bud ..).2 ⟨_,rfl⟩)
  map_id _ := ext (by simp [bud])
  map_comp _ _ := ext (by simp)

@[simp] lemma read_stem {x y} (f : x ⟶ y) :
    read ((stem F).map f) = F.map f := read_send ..

instance : (stem F).Full where
  map_surjective g := by
    obtain ⟨f,hf⟩ := (bears_bud ..).1 (bears g)
    exact ⟨f, ext (by rw [read_stem, hf])⟩

instance [Preadditive A] [Preadditive C] [F.Additive] : (stem F).Additive where
  map_add := ext (by simp)

def stemSense (F : A ⥤ C) : stem F ⋙ sense F ≅ F :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    change read ((stem F).map f) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp, read_stem])

def retract (X : Ovate F) : Retract X ((stem F).obj X.bulb) where
  i := send _ _ X.i (by simpa [Bears,stem,bud] using X.takes)
  r := send _ _ X.r (by simpa [Bears,stem,bud] using X.takes)
  retract := ext (by simp)

instance [IsIdempotentComplete C] : IsIdempotentComplete (Ovate F) where
  idempotents_split X p e := by
    obtain ⟨y, i, r, ir, ri⟩ := IsIdempotentComplete.idempotents_split _
      (read p) (by rw [← read_comp,e])
    obtain ⟨f, hf⟩ := bears p
    rw [← ri] at hf
    let Y : Ovate F :=
      ⟨y, X.bulb, i ≫ X.i, X.r ≫ r, by simpa, f, by simpa using hf⟩
    exact ⟨Y, send _ _ i ⟨f,by simpa [Y] using hf⟩, send _ _ r ⟨f,by simpa [Y] using hf⟩,
      ext (by rw [read_comp,read_send,read_send,read_id]; exact ir),
      ext (by rw [read_comp,read_send,read_send]; exact ri)⟩

section map

variable {B D : Type*} [Category* B] [Category* D]
    {G : B ⥤ D} {P : A ⥤ B} {p : C ⥤ D} (s : P ⋙ G ≅ F ⋙ p)

def corner (x) : G.obj (P.obj x) ≅ p.obj (F.obj x) := s.app x

lemma map_bears {g} (h : X.Bears Y g) :
    ∃ f, G.map f = ((corner s X.bulb).hom ≫ p.map X.r) ≫ p.map g ≫
      p.map Y.i ≫ (corner s Y.bulb).inv := by
  obtain ⟨f,hf⟩ := h
  have e : G.map (P.map f) ≫ (corner s _).hom = (corner s _).hom ≫ p.map (F.map f) := s.hom.naturality f
  exact ⟨P.map f, by erw [← cancel_mono (corner s Y.bulb).hom, e]; simp [hf]⟩

@[instance_reducible]
def out (X : Ovate F) : Ovate G where
  carrier := p.obj X.carrier
  bulb := P.obj X.bulb
  i := p.map X.i ≫ (corner s X.bulb).inv
  r := (corner s X.bulb).hom ≫ p.map X.r
  ir := by simp [← p.map_comp]
  takes := by simpa using map_bears s (bears (𝟙 X))

@[instance_reducible]
def map : Ovate F ⥤ Ovate G where
  obj := out s
  map a := send _ _ (p.map (read a)) (map_bears s (bears a))
  map_id _ := ext (by rw [read_send,read_id,read_id,p.map_id]; rfl)
  map_comp _ _ := ext (by simp)

@[simp] lemma read_map (a : X ⟶ Y) : read ((map s).map a) = p.map (read a) :=
  read_send ..

def square : map s ⋙ sense G ≅ sense F ⋙ p :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun a => by
    erw [Category.id_comp, Category.comp_id]
    exact read_map s a)

instance [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
    [F.Additive] [G.Additive] [p.Additive] : (map s).Additive where
  map_add := ext (by simp)

end map

def into {x} (u : Rig F x) : Rig (sense F) x :=
  ⟨bud F u.rep, u.iso⟩

lemma lift_iff {x y} {u : Rig (sense F) x} {v : Rig (sense F) y} {f} :
    u.Lift v f ↔ u.rep.Bears v.rep (u.iso.hom ≫ f ≫ v.iso.inv) := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [Rig.iso_ap_assoc, Iso.hom_inv_id, Category.comp_id]
    exact bears k
  · intro h
    refine ⟨send _ _ _ h, (Rig.ap_eq_iff ..).2 ?_⟩
    rw [show (sense F).map _ = _ from read_send ..]
    simp

lemma lift_into {x y} {u : Rig F x} {v : Rig F y} {f} :
    (into u).Lift (into v) f ↔ u.Lift v f := by
  rw [lift_iff]
  change (bud F u.rep).Bears (bud F v.rep) (u.iso.hom ≫ f ≫ v.iso.inv) ↔ _
  rw [bears_bud]
  simp [Rig.Lift, Rig.ap_eq_iff, ← Category.assoc]
  refine exists_congr fun g => ?_
  rw [← cancel_mono v.iso.hom]; simp

lemma push_into {B D : Type*} [Category* B] [Category* D]
    {G : B ⥤ D} {P : A ⥤ B} {p : C ⥤ D} (s : P ⋙ G ≅ F ⋙ p)
    {x} (u : Rig F x) :
    ((into u).push (square s)).LIso (into (u.push s)) (.refl _) := by
  let h := corner s u.rep
  constructor <;> rw [lift_iff] <;> refine ⟨𝟙 _,?_⟩
  · change G.map (𝟙 _) = (h.hom ≫ p.map (𝟙 _)) ≫
      ((𝟙 _ ≫ p.map u.iso.hom) ≫ 𝟙 _ ≫ p.map u.iso.inv ≫ h.inv) ≫ 𝟙 _
    simp [← p.map_comp_assoc]
  · change G.map (𝟙 _) = 𝟙 _ ≫
      ((h.hom ≫ p.map u.iso.hom) ≫ 𝟙 _ ≫ p.map u.iso.inv ≫ 𝟙 _) ≫ (p.map (𝟙 _) ≫ h.inv)
    simp

section equivalence

variable {N : Type*} [Category* N] [IsIdempotentComplete C] (H : N ⥤ C)

/-- To recognize Ovate as Karoubi. -/
lemma equivalence (v : ∀ c, ∃ x, Nonempty (Retract c (H.obj x))) [H.Full] [H.Faithful] :
    (Kar.extend H).IsEquivalence := by
  have : (Kar.map H).IsEquivalence := by
    refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
    · intro X Y f g e
      exact Karoubi.hom_ext _ _ (H.map_injective (congrArg Karoubi.Hom.f e))
    · intro X Y f
      obtain ⟨g,h⟩ := H.map_surjective f.f
      refine ⟨⟨g,H.map_injective ?_⟩,Karoubi.hom_ext _ _ h⟩
      rw [H.map_comp,H.map_comp,h]
      exact f.comm
    · intro Y
      obtain ⟨x,⟨q⟩⟩ := v Y.X
      obtain ⟨p,h⟩ := H.map_surjective (q.r ≫ Y.p ≫ q.i)
      let X : Karoubi N := ⟨x,p,H.map_injective (by simp [h])⟩
      refine ⟨X, ⟨⟨⟨q.r ≫ Y.p,?_⟩,⟨Y.p ≫ q.i,?_⟩, Karoubi.hom_ext _ _ ?_, Karoubi.hom_ext _ _ ?_⟩⟩⟩ <;>
        simp [X,h]
  exact inferInstanceAs (Kar.map H ⋙ (toKaroubiEquivalence C).inverse).IsEquivalence

lemma biproducts (v : ∀ c, ∃ x, Nonempty (Retract c (H.obj x))) [H.Full] [H.Faithful]
    [Preadditive N] [Preadditive C] [HasFiniteBiproducts N] :
    HasFiniteBiproducts C := by
  have := equivalence H v
  have : HasFiniteProducts C := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence
    (Kar.extend H).asEquivalence.inverse⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

end equivalence
end Ovate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
