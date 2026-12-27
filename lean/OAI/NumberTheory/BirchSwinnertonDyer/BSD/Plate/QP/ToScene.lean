module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SceneOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Categories
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP

/-!
# Analytification of QP objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic


set_option autoImplicit false
open scoped ComplexConjugate

namespace Plate.QP

variable {R S : Type} [CommRing R] [CommRing S]
  {X Y : QP R} {r s : R →+* ℂ}

abbrev scene (X : QP R) (r : R →+* ℂ) : Scene (X.space.pt r) :=
  X.space.scene r

lemma Dim.cdim {n : ℕ} (h : X.Dim n) (x : X.space.pt r) : (X.scene r).cdim x = n :=
  (X.space.scene_cdim r x).trans (X.space.finrank_tangent n x)

/-- Analytification. -/
@[instance_reducible]
def toScene (r : R →+* ℂ) : QP R ⥤ SceneCat where
  obj X := .of (X.scene r)
  map u := ⟨_,u.hom.hol_app r⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma toScene_space (r : R →+* ℂ) :
    toScene r ⋙ SceneCat.space = ptFunctor r := rfl

lemma Hom.hol_pt (u : X ⟶ Y) (r : R →+* ℂ) :
    (X.scene r).Hol (Y.scene r) (u.pt r) :=
  u.hom.hol_app r

lemma Hom.D_pt (u : X ⟶ Y) (x : X.pt r) :
    (X.scene r).D (Y.scene r) (u.pt r) x = (u.hom.tangent x).restrictScalars ℝ :=
  u.hom.D_app x

section

variable {C : Type*} [Category* C] (F G : C ⥤ SceneCat)

@[instance_reducible]
def sceneLiftNat (η : F ⋙ SceneCat.space ⟶ G ⋙ SceneCat.space)
    (h : ∀ X, (F.obj X).scene.Hol (G.obj X).scene (η.app X)) : F ⟶ G where
  app X := ⟨_,h X⟩
  naturality _ _ u := SceneCat.ext (fun x => CategoryTheory.congr_fun (η.naturality u) x)

@[instance_reducible]
def sceneLiftIso (η : F ⋙ SceneCat.space ≅ G ⋙ SceneCat.space)
    (h : ∀ X, (F.obj X).scene.Hol (G.obj X).scene (η.hom.app X))
    (k : ∀ X, (G.obj X).scene.Hol (F.obj X).scene (η.inv.app X)) : F ≅ G where
  hom := sceneLiftNat F G η.hom h
  inv := sceneLiftNat G F η.inv k
  hom_inv_id := NatTrans.ext (funext fun X => SceneCat.ext fun x =>
    CategoryTheory.congr_fun (η.app X).hom_inv_id x)
  inv_hom_id := NatTrans.ext (funext fun X => SceneCat.ext fun x =>
    CategoryTheory.congr_fun (η.app X).inv_hom_id x)

end

/-- Transport along equality of base points. Strict through base change,
inducing ptTransport. -/
@[instance_reducible]
def sceneTransport (h : r = s) : toScene r ≅ toScene s :=
  sceneLiftIso (toScene r) (toScene s) (ptTransport h) (fun X => X.space.hol_map_id h)
    (fun X => X.space.hol_map_id h.symm)

lemma sceneTransport_space (h : r = s) :
    Functor.isoWhiskerRight (sceneTransport h) SceneCat.space = ptTransport h := rfl

lemma scene_conj_back (h : (conj).comp r = s) : (conj).comp s = r := by
  subst s
  exact RingHom.ext fun x => star_star (r x)

/-- Conjugation on analytifications. -/
@[instance_reducible]
def sceneConj (h : (conj).comp r = s) :
    toScene r ⋙ SceneCat.conjugate ≅ toScene s :=
  sceneLiftIso _ _ (ptConj h) (fun X => X.space.hol_map_conj h)
    (fun X => (Scene.hol_opp_left (M := X.scene s) (N := X.scene r)).mp (X.space.hol_map_conj (scene_conj_back h)))

lemma sceneConj_space (h : (conj).comp r = s) :
    Functor.isoWhiskerRight (sceneConj h) SceneCat.space = ptConj h := rfl


variable (r X Y)

lemma prod_hol_inv :
    ((X.scene r).prod (Y.scene r)).Hol ((X.prod Y).scene r) (fun p => p) := by
  have : AlgebraicGeometry.Smooth (X.space.prod Y.space).scheme.hom := (X.prod Y).smooth
  have : AlgebraicGeometry.IsSeparated (X.space.prod Y.space).scheme.hom := (X.prod Y).separated
  have : AlgebraicGeometry.QuasiCompact (X.space.prod Y.space).scheme.hom := (X.prod Y).qc
  exact X.space.hol_prodHomeo_symm Y.space r

@[instance_reducible]
def sceneProd :
    (toScene r).obj (X.prod Y) ≅ (toScene r).obj X ×ᶜ (toScene r).obj Y where
  hom := ProdCat.cmp (toScene r) X Y
  inv := ⟨_,prod_hol_inv X Y r⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma preserves_toScene : ProdCat.Preserves (toScene r) :=
  fun X Y => (inferInstance : IsIso (sceneProd X Y r).hom)


variable (ι : Type) [Fintype ι]

lemma hol_affine :
    ((affine R ι).scene r).Hol (Salon (ι → ℂ)) (fun x => x) ∧
      (Salon (ι → ℂ)).Hol ((affine R ι).scene r) (fun x => x) := by
  have : AlgebraicGeometry.IsSeparated (Sch.affineSpace R ι).scheme.hom :=
    (affine R ι).separated
  have : AlgebraicGeometry.QuasiCompact (Sch.affineSpace R ι).scheme.hom :=
    (affine R ι).qc
  exact ⟨Sch.AffineSpace.hol_homeo ι r, Sch.AffineSpace.hol_homeo_symm ι r⟩

@[instance_reducible]
def sceneAffine : (toScene r).obj (affine R ι) ≅ SceneCat.salon (ι → ℂ) where
  hom := ⟨_, (hol_affine r ι).1⟩
  inv := ⟨_, (hol_affine r ι).2⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Variant of `toScene` with cheaper defeq through base change, at cost of
`Tx` being syntactically tangent at the base-changed object.
Defeq `toScene` at default transparency. -/
abbrev toSceneBase : QP R ⥤ SceneCat :=
  baseChange r ⋙ toScene (.id ℂ)

end Plate.QP
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
