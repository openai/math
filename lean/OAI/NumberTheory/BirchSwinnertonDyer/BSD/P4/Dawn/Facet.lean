module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Decor
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Connectors at bicartesian squares

We sign the map to the biproduct as `(p, -q)`, and the map from
it as `[r, s]`, following Mathlib's pushout short complex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat

namespace BSD.P4.Dawn

/-- Square shape; we keep data separate from exactness. -/
structure Facet {C : Type*} [Category* C] (X Y : C) where
  A : C
  B : C
  p : X ⟶ A
  q : X ⟶ B
  r : A ⟶ Y
  s : B ⟶ Y

namespace Facet

variable {C D : Type*} [Category* C] [Category* D] {X Y : C}

abbrev map (t : Facet X Y) (F : C ⥤ D) : Facet (F.obj X) (F.obj Y) where
  A := F.obj t.A
  B := F.obj t.B
  p := F.map t.p
  q := F.map t.q
  r := F.map t.r
  s := F.map t.s

structure Compare {X' Y' : C} (t : Facet X Y) (u : Facet X' Y') (x : X ⟶ X') (y : Y ⟶ Y') where
  a : t.A ⟶ u.A
  b : t.B ⟶ u.B
  pa : t.p ≫ a = x ≫ u.p
  qb : t.q ≫ b = x ≫ u.q
  ry : t.r ≫ y = a ≫ u.r
  sy : t.s ≫ y = b ≫ u.s

def natural (t : Facet X Y) {F G : C ⥤ D} (α : F ⟶ G) :
    Compare (t.map F) (t.map G) (α.app X) (α.app Y) where
  a := α.app _
  b := α.app _
  pa := α.naturality _
  qb := α.naturality _
  ry := α.naturality _
  sy := α.naturality _

variable [Abelian C] [Abelian D]

variable (t : Facet X Y)

abbrev M := t.A ⊞ t.B

def f : X ⟶ t.M := biprod.lift t.p (-t.q)

def g : t.M ⟶ Y := biprod.desc t.r t.s

/-- Bicartesian square in SES form. -/
def Tight : Prop := IsSES t.f t.g

variable {t}

lemma Tight.ses (h : t.Tight) : IsSES t.f t.g := h

variable (t)

lemma tight (h : IsPullback t.p t.q t.r t.s) (k : IsPushout t.p t.q t.r t.s) : t.Tight := by
  refine ⟨k.exact_shortComplex.pair, ⟨?_⟩, k.epi_shortComplex_g⟩
  intro W i j e
  change i ≫ biprod.lift _ _ = j ≫ biprod.lift _ _ at e
  exact h.hom_ext (by simpa using e =≫ biprod.fst)
    (by simpa using e =≫ biprod.snd)

variable {t}

namespace Compare

variable {X' Y' : C} {u : Facet X' Y'} {x y} (c : Compare t u x y)

def m : t.M ⟶ u.M := biprod.map c.a c.b

@[reassoc]
lemma fm : t.f ≫ c.m = x ≫ u.f := by
  unfold f m
  ext <;> simp [c.pa,c.qb]

@[reassoc]
lemma gy : t.g ≫ y = c.m ≫ u.g := by
  unfold g m
  ext <;> simp [c.ry,c.sy]

end Compare

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts
variable (t) (F : C ⥤ D) [F.Additive]

def mapM : F.obj t.M ≅ (t.map F).M := F.mapBiprod ..

@[reassoc]
lemma map_f : F.map t.f ≫ (t.mapM F).hom = (t.map F).f := by
  simp only [map, f, mapM]
  rw [← biprod.lift_mapBiprod, F.map_neg, assoc, Iso.inv_hom_id, comp_id]

@[reassoc]
lemma map_g : (t.mapM F).hom ≫ (t.map F).g = F.map t.g := by
  exact biprod.mapBiprod_hom_desc ..

lemma Tight.map [PreservesFiniteLimits F] [PreservesFiniteColimits F] {t : Facet X Y}
    (h : t.Tight) : (t.map F).Tight :=
  (h.ses.map F).of_iso (.refl _) (t.mapM F) (.refl _) (by simp [map_f]) (by simp [map_g])

lemma tight_of_map [F.Faithful] (h : (t.map F).Tight) : t.Tight :=
  Decor.sesReturn F (h.ses.of_iso (.refl _) (t.mapM F).symm (.refl _)
    (by simp [← map_f]) (by simp [← map_g]))


namespace Compare

variable {t F} {X' Y' : D} {u : Facet X' Y'} {x y} (c : Compare (t.map F) u x y)

def along := (t.mapM F).hom ≫ c.m

@[reassoc]
lemma along_f : F.map t.f ≫ c.along = x ≫ u.f := by
  rw [along, map_f_assoc, fm]

@[reassoc]
lemma along_g : F.map t.g ≫ y = c.along ≫ u.g := by
  rw [along, assoc, ← gy, map_g_assoc]

end Compare

end Facet

namespace Facet

variable {C : Type*} [Category* C] [Abelian C]
  {X Y : CochainComplex C ℤ} {t : Facet X Y}

namespace Tight

abbrev δ (h : t.Tight) (i j : ℤ) (eq : i+1=j) := h.ses.δ' i j eq

variable {X' Y' : CochainComplex C ℤ} {u : Facet X' Y'} {x : X ⟶ X'} {y : Y ⟶ Y'}

@[reassoc]
lemma natural (h : t.Tight) (k : u.Tight) (c : Compare t u x y)
    (i j : ℤ) (eq : i+1=j) :
    homologyMap y i ≫ k.δ i j eq = h.δ i j eq ≫ homologyMap x j :=
  h.ses.δ'_natural k.ses x _ y c.fm.symm c.gy.symm ..

variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma map_δ (h : t.Tight) (i j : ℤ) (eq : i+1=j) :
    (h.map (cc F)).δ i j eq ≫ (X.mapHomologyIso F j).hom =
      (Y.mapHomologyIso F i).hom ≫ F.map (h.δ i j eq) := by
  have w := (h.ses.mapComplex F).δ'_natural (h.map (cc F)).ses
    (𝟙 _) (t.mapM (cc F)).hom (𝟙 _)
    ((id_comp _).trans (t.map_f (cc F)).symm)
    ((t.map_g (cc F)).trans (comp_id _).symm)
    i j eq
  simp only [homologyMap_id, id_comp, comp_id] at w
  rw [δ, w, ← Iso.eq_comp_inv, assoc, δ, h.ses.map_δ' F, Iso.hom_inv_id_assoc]

variable [F.Faithful]

set_option backward.isDefEq.respectTransparency false in
lemma fits_δ (h : (t.map (cc F)).Tight) (i j : ℤ) (eq : i+1=j) :
    ((Decor.given (cc F) Y).homology i).Fits
      ((Decor.given (cc F) X).homology j) (h.δ i j eq) := by
  have k := tight_of_map t (cc F) h
  refine ⟨k.δ i j eq, ?_⟩
  rw [Decor.homology_hom, Decor.homology_hom]
  simpa only [Decor.given, Iso.refl_hom, homologyMap_id, id_comp] using k.map_δ F i j eq

end Tight

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

lemma zero_biprod {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] {U V : C} (u : IsZero (F.obj U)) (v : IsZero (F.obj V)) :
    IsZero (F.obj (U ⊞ V)) := by
  apply IsZero.of_iso _ (F.mapBiprod ..)
  rw [IsZero.iff_id_eq_zero]
  exact biprod.hom_ext _ _ (u.eq_of_tgt _ _) (v.eq_of_tgt _ _)

lemma zero_mid {i : ℤ} (u : IsZero (t.A.homology i)) (v : IsZero (t.B.homology i)) :
    IsZero (t.M.homology i) := zero_biprod (homologyFunctor _ _ i) u v

lemma Tight.epi (h : t.Tight) (i j : ℤ) (eq : i+1=j)
    (u : IsZero (t.A.homology j)) (v : IsZero (t.B.homology j)) : Epi (h.δ i j eq) :=
  (h.ses.exact₁' ..).epi_iff.mpr ((zero_mid u v).eq_of_tgt _ _)

/-- The connector is an isomorphism (criterion). -/
structure Hop (t : Facet X Y) : Prop where
  tight : t.Tight
  a : t.A.Acyclic
  b : t.B.Acyclic

namespace Hop

lemma iso (h : Hop t) (i j : ℤ) (eq : i+1=j) : IsIso (h.tight.δ i j eq) := by
  have := h.tight.epi i j eq (h.a _).isZero_homology (h.b _).isZero_homology
  have := (h.tight.ses.exact₃' i j eq).mono_iff.mpr
    ((zero_mid (h.a _).isZero_homology (h.b _).isZero_homology).eq_of_src _ _)
  exact isIso_of_mono_of_epi _


/-- Signed connector. -/
def jump (h : Hop t) (i j : ℤ) (eq : i+1=j) (z : ℤˣ) :
    Y.homology i ≅ X.homology j :=
  have := h.iso i j eq
  { hom := (z:ℤ) • h.tight.δ i j eq
    inv := (↑z⁻¹:ℤ) • inv (h.tight.δ i j eq)
    hom_inv_id := by rw [zsmul_comp, comp_zsmul, smul_smul, Units.mul_inv, one_smul, IsIso.hom_inv_id]
    inv_hom_id := by rw [zsmul_comp, comp_zsmul, smul_smul, Units.inv_mul, one_smul, IsIso.inv_hom_id] }

@[reassoc]
lemma jump_hom (h : Hop t) (i j : ℤ) (eq : i+1=j) (z : ℤˣ) :
    (h.jump i j eq z).hom = (z:ℤ) • h.tight.δ i j eq := rfl

variable {X' Y' : CochainComplex C ℤ} {u : Facet X' Y'} {x : X ⟶ X'} {y : Y ⟶ Y'}

@[reassoc]
lemma natural (h : Hop t) (k : Hop u) (c : Compare t u x y) (i j : ℤ) (eq : i+1=j) (z : ℤˣ) :
    homologyMap y i ≫ (k.jump i j eq z).hom =
      (h.jump i j eq z).hom ≫ homologyMap x j := by
  rw [jump_hom, jump_hom, zsmul_comp, comp_zsmul, Tight.natural h.tight k.tight c]

end Hop
end Facet
end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
