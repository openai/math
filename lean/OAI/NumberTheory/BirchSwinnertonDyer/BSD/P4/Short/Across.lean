module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

/-!
# Transporting arrows
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open CategoryTheory SharedCat

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable {A B A' B' : C}

/-- Transport the arrow `f` to `g` along isos `a` and `b`. -/
structure Across (a : A ≅ A') (b : B ≅ B') (f : A ⟶ B) (g : A' ⟶ B') : Prop where
  hom : a.hom ≫ g = f ≫ b.hom

namespace Across

attribute [reassoc] hom
variable {a : A ≅ A'} {b : B ≅ B'} {f : A ⟶ B} {g : A' ⟶ B'}

lemma refl (f : A ⟶ B) : Across (.refl _) (.refl _) f f := ⟨by simp⟩

lemma symm (h : Across a b f g) : Across a.symm b.symm g f :=
  ⟨by rw [← cancel_epi a.hom, ← Category.assoc, ← Category.assoc a.hom g, h.hom]; simp⟩

@[reassoc]
lemma inv (h : Across a b f g) : a.inv ≫ f = g ≫ b.inv := h.symm.hom

lemma trans {A'' B'' : C} {a' : A' ≅ A''} {b' : B' ≅ B''} {f' : A'' ⟶ B''}
    (h : Across a b f g) (k : Across a' b' g f') :
    Across (a ≪≫ a') (b ≪≫ b') f f' :=
  ⟨by simp [k.hom, h.hom_assoc]⟩


lemma id (a : A ≅ A') : Across a a (𝟙 A) (𝟙 A') := ⟨by simp⟩

lemma comp {X Y : C} {z : X ≅ Y} {u : B ⟶ X} {v : B' ⟶ Y}
    (h : Across a b f g) (k : Across b z u v) :
    Across a z (f ≫ u) (g ≫ v) :=
  ⟨by rw [h.hom_assoc,k.hom,Category.assoc]⟩

lemma unique {g'} (h : Across a b f g) (k : Across a b f g') : g = g' :=
  (cancel_epi a.hom).mp (h.hom.trans k.hom.symm)

lemma eq {f' g'} (h : Across a b f g) (k : Across a b f' g') (p : f = f') : g = g' :=
  h.unique (p ▸ k)

lemma carry (a : A ≅ A') (b : B ≅ B') (f : A ⟶ B) :
    Across a b f (a.inv ≫ f ≫ b.hom) :=
  ⟨by simp⟩

lemma map (F : C ⥤ D) (h : Across a b f g) :
    Across (F.mapIso a) (F.mapIso b) (F.map f) (F.map g) :=
  ⟨by simp only [Functor.mapIso_hom,← Functor.map_comp,h.hom]⟩

lemma nat {F G : C ⥤ D} (e : F ≅ G) (f : A ⟶ B) :
    Across (e.app A) (e.app B) (F.map f) (G.map f) :=
  ⟨(e.hom.naturality f).symm⟩


lemma bi [Preadditive C] [Preadditive D] [Preadditive E] (F : BiAdd C D E)
    {X X' Y Y' : D} {x : X ≅ X'} {y : Y ≅ Y'} {u : X ⟶ Y} {v : X' ⟶ Y'}
    (h : Across a b f g) (k : Across x y u v) :
    Across (F.iso a x) (F.iso b y) (F.map f u) (F.map g v) :=
  ⟨by simp only [BiAdd.iso_hom, BiAdd.comp_map,h.hom,k.hom]⟩

end Across
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
