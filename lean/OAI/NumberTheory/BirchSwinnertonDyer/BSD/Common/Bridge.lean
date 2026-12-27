module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density

/-!
# Transfer across models and base change
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

variable {X Y : Sch R}

lemma compareModel_app (m n : X.Model) (f : R →+* S) (x : X.pt f) :
    m.equiv f x ≫ (compareModel m n).hom = n.equiv f x :=
  modelHom_app _ _ (𝟙 X) _ _

lemma compareModel_naturality (m m' : X.Model) (n n' : Y.Model) (u : X ⟶ Y) :
    (compareModel m m').hom ≫ modelHom m' n' u =
      modelHom m n u ≫ (compareModel n n').hom := by
  change modelHom m m' (𝟙 _) ≫ _ = _ ≫ modelHom n n' (𝟙 _)
  rw [← modelHom_comp, ← modelHom_comp, Category.id_comp, Category.comp_id]

lemma prop_model_iff (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    (m n : X.Model) : P m.obj.hom ↔ P n.obj.hom := by
  rw [← Over.w (compareModel m n).hom, P.cancel_left_of_respectsIso]

lemma prop_modelHom_iff (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    (m : X.Model) (n : Y.Model) (u : X ⟶ Y) :
    P (modelHom m n u).left ↔ P u.scheme.left := by
  rw [← P.cancel_right_of_respectsIso _ (compareModel n Y.model).hom.left,
    ← Over.comp_left, ← compareModel_naturality m X.model, Over.comp_left,
    P.cancel_left_of_respectsIso]
  rfl

lemma test_ext_left {Y : Scheme.{0}} {u v : X.scheme.left ⟶ Y}
    (h : ∀ {S} [CommRing S] (a : R →+* S) (x : X.pt a),
      (X.model.equiv a x).left ≫ u = (X.model.equiv a x).left ≫ v) : u = v := by
  apply AffineDensity.ext
  intro S x
  let a := spPreimage (x ≫ X.scheme.hom)
  let y : spOver a ⟶ X.scheme := Over.homMk x (spMap_spPreimage _).symm
  change y.left ≫ _ = y.left ≫ _
  obtain ⟨z,hz⟩ := (X.model.equiv a).surjective y
  rw [← hz]
  exact h _ _

def bcIso (X : Sch R) (a : R →+* S) :
    (X.bc a).scheme ≅ (Over.pullback (spMap a)).obj X.scheme :=
  compareModel (X.bc a).model (X.model.bc a)

def bcProj (X : Sch R) (a : R →+* S) : (X.bc a).scheme.left ⟶ X.scheme.left :=
  (X.bcIso a).hom.left ≫ pullback.fst _ _

set_option backward.isDefEq.respectTransparency false in
lemma isPullback_bc (X : Sch R) (a : R →+* S) :
    IsPullback (X.bcProj a) (X.bc a).scheme.hom X.scheme.hom (spMap a) := by
  change IsPullback (_ ≫ _) _ _ _

  have w : (X.bcIso a).hom.left ≫ pullback.snd _ _ = (X.bc a).scheme.hom :=
    Over.w (X.bcIso a).hom
  refine .of_iso_pullback ⟨?_⟩ ((Over.forget _).mapIso (X.bcIso a)) rfl w
  rw [Category.assoc, pullback.condition, ← Category.assoc, w]

lemma bcProj_app (X : Sch R) (a : R →+* S) (f : S →+* T) (x : (X.bc a).pt f) :
    ((X.bc a).model.equiv f x).left ≫ X.bcProj a = (X.model.equiv (f.comp a) x).left := by
  have e : (X.bc a).model.equiv f x ≫ (X.bcIso a).hom = (X.model.bc a).equiv f x :=
    compareModel_app (X.bc a).model (X.model.bc a) f x
  rw [bcProj, ← Category.assoc, ← Over.comp_left, e]
  exact pullback.lift_fst _ _ _

lemma bcProj_naturality (u : X ⟶ Y) (a : R →+* S) :
    (u.bc a).scheme.left ≫ Y.bcProj a = X.bcProj a ≫ u.scheme.left := by
  apply test_ext_left
  intro T _ f x
  rw [← Category.assoc, ← Over.comp_left, scheme_app, bcProj_app,
    ← Category.assoc, bcProj_app]
  exact congrArg (·.left) (scheme_app u (f.comp a) x).symm

lemma isPullback_bcProj (u : X ⟶ Y) (a : R →+* S) :
    IsPullback (u.bc a).scheme.left (X.bcProj a) (Y.bcProj a) u.scheme.left := by
  apply IsPullback.of_right _ (bcProj_naturality u a) (Y.isPullback_bc a).flip
  rw [Over.w, Over.w]
  exact (X.isPullback_bc a).flip

lemma prop_bc (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    (u : X ⟶ Y) (h : P u.scheme.left) (a : R →+* S) : P (u.bc a).scheme.left :=
  MorphismProperty.of_isPullback (isPullback_bcProj u a).flip h

end Sch

namespace GS

lemma prop_bc (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    {G H : GS R} (u : G ⟶ H) (h : P u.scheme.left) (a : R →+* S) :
    P (u.bc a).scheme.left := Sch.prop_bc P u.space h a

variable {K : Type} [Field K]

lemma LocallyFiniteType.onModel (G : GS R) [h : G.LocallyFiniteType] (m : G.Model) :
    LocallyOfFiniteType m.obj.hom := by
  obtain ⟨n,hn⟩ := h.exists_model
  rw [Sch.prop_model_iff (@LocallyOfFiniteType) m n]
  exact hn

instance (priority := low) (G : GS R) [G.LocallyFiniteType] : LocallyOfFiniteType G.scheme.hom :=
  (LocallyFiniteType.onModel G G.model)

lemma FiniteType.onModel (G : GS R) [h : G.FiniteType] (m : G.Model) :
    LocallyOfFiniteType m.obj.hom ∧ QuasiCompact m.obj.hom := by
  obtain ⟨n,hn⟩ := h.exists_model
  rw [Sch.prop_model_iff (@LocallyOfFiniteType) m n,
    Sch.prop_model_iff (@QuasiCompact) m n]
  exact hn

instance (priority := low) (G : GS R) [G.FiniteType] : QuasiCompact G.scheme.hom :=
  (FiniteType.onModel G G.model).2

lemma IsSmooth.onModel (G : GS R) [h : G.IsSmooth] (m : G.Model) :
    Smooth m.obj.hom := by
  obtain ⟨n,hn⟩ := h.exists_model
  rw [Sch.prop_model_iff (@Smooth) m n]
  exact hn

instance (priority := low) (G : GS R) [G.IsSmooth] : Smooth G.scheme.hom :=
  (IsSmooth.onModel G G.model)

lemma GeomConnected.onModel (G : GS R) [h : G.GeomConnected] (m : G.Model) :
    GeometricallyConnected m.obj.hom := by
  obtain ⟨n,hn⟩ := h.exists_model
  rw [Sch.prop_model_iff (@GeometricallyConnected) m n]
  exact hn

instance (priority := low) (G : GS R) [G.GeomConnected] : GeometricallyConnected G.scheme.hom :=
  (GeomConnected.onModel G G.model)

lemma Separated.onModel (G : GS R) [h : G.Separated] (m : G.Model) :
    IsSeparated m.obj.hom := by
  obtain ⟨n,hn⟩ := h.exists_model
  rw [Sch.prop_model_iff (@IsSeparated) m n]
  exact hn

instance (priority := low) (G : GS R) [G.Separated] : IsSeparated G.scheme.hom :=
  (Separated.onModel G G.model)

lemma IsAV.onModel (G : GS K) [h : G.IsAV] (m : G.Model) :
    Smooth m.obj.hom ∧ IsProper m.obj.hom ∧ GeometricallyIntegral m.obj.hom := by
  obtain ⟨n,hn⟩ := h.exists_model
  rw [Sch.prop_model_iff (@Smooth) m n,
    Sch.prop_model_iff (@IsProper) m n,
    Sch.prop_model_iff (@GeometricallyIntegral) m n]
  exact hn

instance (priority := low) (G : GS K) [G.IsAV] : IsProper G.scheme.hom :=
  (IsAV.onModel G G.model).2.1

instance (priority := low) (G : GS K) [G.IsAV] : GeometricallyIntegral G.scheme.hom :=
  (IsAV.onModel G G.model).2.2

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
