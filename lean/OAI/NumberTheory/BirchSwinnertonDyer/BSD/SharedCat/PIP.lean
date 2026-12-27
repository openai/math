module

public import OAI.NumberTheory.BirchSwinnertonDyer.All

/-!
# Ind-pro and pro-ind-pro notation

Thin collection of abbreviations `IP`, `PIP` for `Ind (Pro C)`, `Pro (IP C)` and
iterated embeddings `const`, change of base category `map`.

For a compositional API to change of base, see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tunnel`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat

universe v u u'

abbrev IP (C : Type u) [Category.{v} C] := Ind (Pro C)
abbrev PIP (C : Type u) [Category.{v} C] := Pro (IP C)

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v} D]

def IP.const : C ⥤ IP C := Pro.const ⋙ Ind.yoneda
def PIP.const : C ⥤ PIP C := IP.const ⋙ Pro.const
def PIP.ofPro : Pro C ⥤ PIP C := Ind.yoneda ⋙ Pro.const

instance : (IP.const (C := C)).Full := by
  unfold IP.const; infer_instance

instance : (IP.const (C := C)).Faithful := by
  unfold IP.const; infer_instance

instance : PreservesFiniteLimits (IP.const (C := C)) := by
  unfold IP.const; infer_instance

instance : PreservesFiniteColimits (IP.const (C := C)) := by
  unfold IP.const; infer_instance

instance [Abelian C] : (IP.const (C := C)).Additive := by
  unfold IP.const; infer_instance

instance : (PIP.const (C := C)).Full := by
  unfold PIP.const; infer_instance

instance : (PIP.const (C := C)).Faithful := by
  unfold PIP.const; infer_instance

instance : PreservesFiniteLimits (PIP.const (C := C)) := by
  unfold PIP.const; infer_instance

instance : PreservesFiniteColimits (PIP.const (C := C)) := by
  unfold PIP.const; infer_instance

instance [Abelian C] : (PIP.const (C := C)).Additive := by
  unfold PIP.const; infer_instance

instance : (PIP.ofPro (C := C)).Full := by
  unfold PIP.ofPro; infer_instance

instance : (PIP.ofPro (C := C)).Faithful := by
  unfold PIP.ofPro; infer_instance

instance : PreservesFiniteLimits (PIP.ofPro (C := C)) := by
  unfold PIP.ofPro; infer_instance

instance : PreservesFiniteColimits (PIP.ofPro (C := C)) := by
  unfold PIP.ofPro; infer_instance

instance [Abelian C] : (PIP.ofPro (C := C)).Additive := by
  unfold PIP.ofPro; infer_instance


section

variable {A B C A' B' C' A'' B'' C'' : Type*} [Category* A] [Category* B] [Category* C]
  [Category* A'] [Category* B'] [Category* C']
  [Category* A''] [Category* B''] [Category* C'']

/-- Helper for square natural isos with cleanly typed components. -/
structure SqIso (i : A ⥤ B) (i' : A' ⥤ B') (F : A ⥤ A') (G : B ⥤ B') where
  iso : i ⋙ G ≅ F ⋙ i'

namespace SqIso

variable {i : A ⥤ B} {j : B ⥤ C} {i' : A' ⥤ B'} {j' : B' ⥤ C'}
  {i'' : A'' ⥤ B''} {j'' : B'' ⥤ C''}
  {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
  {F' : A' ⥤ A''} {G' : B' ⥤ B''} {H' : C' ⥤ C''}

variable (α : SqIso i i' F G)

def app (x : A) : G.obj (i.obj x) ≅ i'.obj (F.obj x) := α.iso.app x

@[reassoc]
lemma naturality {x y : A} (f : x ⟶ y) :
    G.map (i.map f) ≫ (α.app y).hom = (α.app x).hom ≫ i'.map (F.map f) :=
  α.iso.hom.naturality f

@[reassoc]
lemma inv_naturality {x y : A} (f : x ⟶ y) :
    i'.map (F.map f) ≫ (α.app y).inv = (α.app x).inv ≫ G.map (i.map f) :=
  α.iso.inv.naturality f

lemma ext (α' : SqIso i i' F G) (h : ∀ x, (α.app x).hom = (α'.app x).hom) :
    α = α' := by
  cases α
  cases α'
  congr 1
  ext x
  exact h x

def id (i : A ⥤ B) : SqIso i i (𝟭 _) (𝟭 _) := ⟨Iso.refl i⟩

lemma id_app (i : A ⥤ B) (x : A) : (id i).app x = Iso.refl (i.obj x) := rfl

set_option backward.isDefEq.respectTransparency false in
def h (β : SqIso j j' G H) : SqIso (i ⋙ j) (i' ⋙ j') F H :=
  ⟨(Functor.isoWhiskerLeft i β.iso).trans (Functor.isoWhiskerRight α.iso j')⟩

lemma h_app (β : SqIso j j' G H) (x : A) :
    (α.h β).app x = β.app (i.obj x) ≪≫ j'.mapIso (α.app x) := rfl

set_option backward.isDefEq.respectTransparency false in
def v (β : SqIso i' i'' F' G') : SqIso i i'' (F ⋙ F') (G ⋙ G') :=
  ⟨(Functor.isoWhiskerRight α.iso G').trans (Functor.isoWhiskerLeft F β.iso)⟩

lemma v_app (β : SqIso i' i'' F' G') (x : A) :
    (α.v β).app x = G'.mapIso (α.app x) ≪≫ β.app (F.obj x) := rfl

lemma h_id (i : A ⥤ B) (j : B ⥤ C) : (id i).h (id j) = id (i ⋙ j) := by
  refine ext _ _ fun x => ?_
  change 𝟙 (j.obj (i.obj x)) ≫ j.map (𝟙 _) = 𝟙 _
  simp

lemma interchange (β : SqIso j j' G H) (γ : SqIso i' i'' F' G')
    (δ : SqIso j' j'' G' H') :
    (α.v γ).h (β.v δ) = (α.h β).v (γ.h δ) := by
  refine ext _ _ fun x => ?_
  change
    (H'.map (β.app (i.obj x)).hom ≫ (δ.app (G.obj (i.obj x))).hom) ≫
      j''.map (G'.map (α.app x).hom ≫ (γ.app (F.obj x)).hom) =
    H'.map ((β.app (i.obj x)).hom ≫ j'.map (α.app x).hom) ≫
      (δ.app (i'.obj (F.obj x))).hom ≫ j''.map (γ.app (F.obj x)).hom
  rw [Category.assoc, j''.map_comp, H'.map_comp_assoc, δ.naturality_assoc]


variable {Fb Fc : A ⥤ A'} {Gb Gc : B ⥤ B'} {Hb : C ⥤ C'}

def restrict (β : SqIso i i' Fb Gb) (f : F ⟶ Fb) : i ⋙ G ⟶ i ⋙ Gb :=
  α.iso.hom ≫ Functor.whiskerRight f i' ≫ β.iso.inv

structure Compatible (β : SqIso i i' Fb Gb) (f : F ⟶ Fb) (g : G ⟶ Gb) : Prop where
  w (x : A) :
    g.app (i.obj x) ≫ (β.app x).hom = (α.app x).hom ≫ i'.map (f.app x)

attribute [reassoc] Compatible.w

lemma compatible_id : Compatible α α (𝟙 F) (𝟙 G) := ⟨by simp⟩

namespace Compatible

variable {α} {β : SqIso i i' Fb Gb} {f : F ⟶ Fb} {g : G ⟶ Gb}

lemma iff_restrict :
    Compatible α β f g ↔ ∀ x, g.app (i.obj x) = (α.restrict β f).app x := by
  change _ ↔ ∀ x, g.app (i.obj x) = (α.app x).hom ≫ i'.map (f.app x) ≫ (β.app x).inv
  constructor
  · intro h x
    rw [← h.w_assoc, Iso.hom_inv_id, Category.comp_id]
  · intro h
    refine ⟨fun x => ?_⟩
    rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma eq_of_eq (h : Compatible α β f g) {f' : F ⟶ Fb} {g' : G ⟶ Gb}
    (h' : Compatible α β f' g') (e : f = f') (x : A) :
    g.app (i.obj x) = g'.app (i.obj x) := by
  rw [iff_restrict.mp h, iff_restrict.mp h', e]

lemma comp {γ : SqIso i i' Fc Gc} {f' : Fb ⟶ Fc} {g' : Gb ⟶ Gc}
    (u : Compatible α β f g) (v : Compatible β γ f' g') :
    Compatible α γ (f ≫ f') (g ≫ g') := by
  refine ⟨fun x => ?_⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, i'.map_comp, Category.assoc, v.w, u.w_assoc]

lemma h {γ : SqIso j j' G H} {δ : SqIso j j' Gb Hb} {k : H ⟶ Hb}
    (u : Compatible α β f g) (v : Compatible γ δ g k) :
    Compatible (α.h γ) (β.h δ) f k := by
  refine ⟨fun x => ?_⟩
  change
    k.app (j.obj (i.obj x)) ≫ (δ.app (i.obj x)).hom ≫ j'.map (β.app x).hom =
    ((γ.app (i.obj x)).hom ≫ j'.map (α.app x).hom) ≫ j'.map (i'.map (f.app x))
  rw [Category.assoc, v.w_assoc, ← j'.map_comp, ← j'.map_comp, u.w]

lemma whiskerRight (u : Compatible α β f g) (γ : SqIso i' i'' F' G') :
    Compatible (α.v γ) (β.v γ) (Functor.whiskerRight f F') (Functor.whiskerRight g G') := by
  refine ⟨fun x => ?_⟩
  change
    G'.map (g.app (i.obj x)) ≫ G'.map (β.app x).hom ≫ (γ.app (Fb.obj x)).hom =
    (G'.map (α.app x).hom ≫ (γ.app (F.obj x)).hom) ≫ i''.map (F'.map (f.app x))
  rw [Category.assoc, ← G'.map_comp_assoc, u.w, G'.map_comp_assoc, γ.naturality]

lemma whiskerLeft {a : A'' ⥤ A} {b : B'' ⥤ B} (u : Compatible α β f g)
    (γ : SqIso i'' i a b) :
    Compatible (γ.v α) (γ.v β) (Functor.whiskerLeft a f) (Functor.whiskerLeft b g) := by
  refine ⟨fun x => ?_⟩
  change
    g.app (b.obj (i''.obj x)) ≫ Gb.map (γ.app x).hom ≫ (β.app (a.obj x)).hom =
    (G.map (γ.app x).hom ≫ (α.app (a.obj x)).hom) ≫ i'.map (f.app (a.obj x))
  rw [Category.assoc, ← g.naturality_assoc, u.w]

end Compatible

end SqIso
end

abbrev IP.map (F : C ⥤ D) : IP C ⥤ IP D := Ind.map (Pro.map F)
abbrev PIP.map (F : C ⥤ D) : PIP C ⥤ PIP D := Pro.map (IP.map F)

variable {F G : C ⥤ D}

abbrev IP.mapNatTrans (α : F ⟶ G) : IP.map F ⟶ IP.map G :=
  Ind.mapNatTrans (Pro.mapNatTrans α)

abbrev PIP.mapNatTrans (α : F ⟶ G) : PIP.map F ⟶ PIP.map G :=
  Pro.mapNatTrans (IP.mapNatTrans α)

def IP.constCompMapIso (F : C ⥤ D) :
    IP.const ⋙ IP.map F ≅ F ⋙ IP.const :=
  (SqIso.h ⟨Pro.constCompMapIso F⟩ ⟨Ind.yonedaCompMapIso _⟩).iso

def PIP.constCompMapIso (F : C ⥤ D) :
    PIP.const ⋙ PIP.map F ≅ F ⋙ PIP.const :=
  (SqIso.h ⟨IP.constCompMapIso F⟩ ⟨Pro.constCompMapIso _⟩).iso

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
