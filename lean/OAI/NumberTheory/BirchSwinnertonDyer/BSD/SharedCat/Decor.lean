module
public import OAI.NumberTheory.BirchSwinnertonDyer.MapExact
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Decorations (underlying object lifts, up to isomorphism)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex

variable {A C : Type*} [Category* A] [Category* C]
  {F : A ⥤ C} {X Y Z : C}

/-- A lift of an object through F, with an isomorphism. -/
structure Decor (F : A ⥤ C) (X : C) where
  on : A
  view : X ≅ F.obj on

namespace Decor

def given (F : A ⥤ C) (a : A) : Decor F (F.obj a) :=
  ⟨a, Iso.refl _⟩

/-- Pull a decoration back along an isomorphism. -/
def along (y : Decor F Y) (e : X ≅ Y) : Decor F X :=
  ⟨y.on, e ≪≫ y.view⟩

/-- A morphism respects decorations. -/
def Fits (x : Decor F X) (y : Decor F Y) (f : X ⟶ Y) : Prop :=
  ∃ g : x.on ⟶ y.on, f ≫ y.view.hom = x.view.hom ≫ F.map g

variable {x : Decor F X} {y : Decor F Y} {z : Decor F Z}

lemma fits_id (x : Decor F X) : x.Fits x (𝟙 _) := ⟨𝟙 _, by simp⟩

lemma fits_map (F : A ⥤ C) {a b : A} (f : a ⟶ b) :
    (given F a).Fits (given F b) (F.map f) :=
  ⟨f, by simp [given]⟩

lemma Fits.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : x.Fits y f) (hg : y.Fits z g) : x.Fits z (f ≫ g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a ≫ b, by rw [assoc, hb, ← assoc, ha, assoc, F.map_comp]⟩

lemma Fits.inv {e : X ≅ Y} [F.ReflectsIsomorphisms]
    (h : x.Fits y e.hom) : y.Fits x e.inv := by
  obtain ⟨a,ha⟩ := h
  have : IsIso (F.map a) := by
    rw [← isIso_comp_left_iff x.view.hom, ← ha]
    infer_instance
  have := isIso_of_reflects_iso a F
  exact ⟨CategoryTheory.inv a, by
    rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, ← assoc, ha,
      F.map_inv, assoc, IsIso.hom_inv_id, comp_id]⟩

lemma Fits.symm {x x' : Decor F X} [F.ReflectsIsomorphisms]
    (h : x.Fits x' (𝟙 _)) : x'.Fits x (𝟙 _) :=
  Fits.inv (e := Iso.refl _) h

lemma fits_along (y : Decor F Y) (e : X ≅ Y) :
    (y.along e).Fits y e.hom := ⟨𝟙 _, by simp [along]⟩

lemma fits_along_inv (y : Decor F Y) (e : X ≅ Y) :
    y.Fits (y.along e) e.inv := ⟨𝟙 _, by simp [along]⟩

section
variable [HasZeroMorphisms A] [HasZeroMorphisms C] [F.PreservesZeroMorphisms]

lemma fits_zero (x : Decor F X) (y : Decor F Y) :
    x.Fits y 0 := ⟨0, by simp⟩

end

variable [Abelian A] [Abelian C] [F.Additive]

lemma Fits.zsmul {f : X ⟶ Y} (h : x.Fits y f) (n : ℤ) :
    x.Fits y (n • f) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨n • a, by rw [Preadditive.zsmul_comp, ha, F.map_zsmul,
    Preadditive.comp_zsmul]⟩

end Decor

variable [Abelian A] [Abelian C]

/-- Through complexes. -/
abbrev cc (F : A ⥤ C) [F.Additive] := F.mapHomologicalComplex (.up ℤ)

namespace Decor

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {K L : CochainComplex C ℤ}
  (k : Decor (cc F) K) (l : Decor (cc F) L)

/-- Induced decoration on cohomology. -/
def homology (n : ℤ) : Decor F (K.homology n) :=
  ⟨k.on.homology n, (homologyFunctor _ _ n).mapIso k.view ≪≫
    k.on.mapHomologyIso F n⟩

lemma homology_hom (n) :
    (k.homology n).view.hom =
      homologyMap k.view.hom n ≫ (k.on.mapHomologyIso F n).hom := rfl

variable {k l}

set_option backward.isDefEq.respectTransparency false

lemma Fits.homology {f : K ⟶ L} (h : k.Fits l f) (n) :
    (k.homology n).Fits (l.homology n) (homologyMap f n) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨homologyMap g n, ?_⟩
  rw [k.homology_hom, l.homology_hom, ← assoc, ← homologyMap_comp, hg,
    homologyMap_comp, assoc, assoc, mapHomologyIso_hom_naturality]

variable [F.Faithful]

lemma sesReturn (H : A ⥤ C) [H.Faithful] [H.PreservesZeroMorphisms]
    {X Y Z : A} {a : X ⟶ Y} {b : Y ⟶ Z}
    (h : IsSES (H.map a) (H.map b)) : IsSES a b := by
  have w : a ≫ b = 0 := H.map_injective (by rw [H.map_comp, h.zero, H.map_zero])
  exact (ShortExact.reflects_shortExact_of_faithful H
    (S := .mk a b w) h.shortExact).ses

lemma fits_δ {M : CochainComplex C ℤ} {m : Decor (cc F) M}
    {f : K ⟶ L} {g : L ⟶ M} (h : IsSES f g)
    (hf : k.Fits l f) (hg : l.Fits m g) (n) :
    (m.homology n).Fits (k.homology (n+1)) (h.δ n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have e : IsSES a b := sesReturn (cc F)
    (h.of_iso k.view l.view m.view ha.symm hb.symm)
  refine ⟨e.δ n, ?_⟩
  have w := h.δ_natural (e.mapComplex F) k.view.hom l.view.hom m.view.hom ha.symm hb.symm n
  rw [homology_hom, homology_hom, ← assoc, ← w, assoc, assoc]
  congr 1
  rw [← Iso.inv_comp_eq, ← assoc, ← e.map_δ' F n (n+1) rfl]
  simp [IsSES.δ]

end Decor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
