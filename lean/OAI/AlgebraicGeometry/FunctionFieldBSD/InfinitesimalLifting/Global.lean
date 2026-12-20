module

public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global

/-! # Affinization with the stalk-section model of functions -/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence Function

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} {A : Type} [CommRing A]

lemma Hom.toSec_spSections (f : X ⟶ Sp A) (a : A) :
    X.𝒪.toSec (⊤ : X.Opens) (f.spSections a) =
      X.secEquiv ⊤ (Sp.adj f a) := by
  rw [show X.𝒪.toSec _ _ = f.spSec ⊤ a from rfl, Hom.spSec_eq, Sp.adj_apply]
  simp [appLE, appTop]
  change ((app f ⊤ ≫ 𝟙 Γ(X, f ⁻¹ᵁ (⊤ : (Sp A).Opens))) (Sp.global a)) =
    (app f ⊤) (Sp.global a)
  rw [Category.comp_id]

lemma bijective_toSec_top (X : Scheme.{0}) :
    Bijective (X.𝒪.toSec (⊤ : X.Opens)) := by
  constructor
  · intro s t h
    ext x _
    exact congrArg (fun z => z x ⟨trivial⟩) h
  intro f
  obtain ⟨x,rfl⟩ := (X.secEquiv ⊤).surjective f
  exact ⟨X.toSpecΓ.spSections x, by rw [Hom.toSec_spSections,Sp.adj_toSpecΓ]; rfl⟩

def sectionsEquiv (X : Scheme.{0}) : Γ(X, ⊤) ≃+* X.𝒪.Sections :=
  (X.secEquiv ⊤).trans (RingEquiv.ofBijective _ (bijective_toSec_top X)).symm

lemma toSec_sectionsEquiv (x : Γ(X, ⊤)) :
    X.𝒪.toSec (⊤ : X.Opens) (X.sectionsEquiv x) = X.secEquiv ⊤ x :=
  (RingEquiv.ofBijective _ (bijective_toSec_top X)).apply_symm_apply _

lemma sectionsEquiv_apply (x : Γ(X, ⊤)) (p : X) :
    X.sectionsEquiv x p () = X.germOs ⊤ p trivial x :=
  congrArg (fun f => f p ⟨trivial⟩) (toSec_sectionsEquiv x)

lemma Hom.spSections_eq (f : X ⟶ Sp A) (a : A) :
    f.spSections a = X.sectionsEquiv (Sp.adj f a) := by
  apply (bijective_toSec_top X).1
  rw [toSec_spSections,toSec_sectionsEquiv]

lemma Hom.spSections_bijective_iff (f : X ⟶ Sp A) :
    Bijective f.spSections ↔ Bijective (fun x => f.appTop x) := by
  rw [show (⇑f.spSections) = X.sectionsEquiv ∘ ((fun x => f.appTop x) ∘ Sp.global)
    from funext (fun a => f.spSections_eq _)]
  exact (Bijective.of_comp_iff' X.sectionsEquiv.bijective _).trans
    (Bijective.of_comp_iff _ Sp.global.bijective)

lemma Hom.ext_spSections {f g : X ⟶ Sp A} (e : f.spSections = g.spSections) : f = g := by
  apply Sp.adj.injective
  ext a
  apply X.sectionsEquiv.injective
  rw [← spSections_eq,← spSections_eq,e]

def toSpSections (X : Scheme.{0}) : X ⟶ Sp X.𝒪.Sections :=
  Sp.adj.symm X.sectionsEquiv.symm.toRingHom

@[simp] lemma toSpSections_spSections :
    X.toSpSections.spSections = .id _ := by
  ext a : 1
  rw [Hom.spSections_eq,toSpSections,Equiv.apply_symm_apply]
  exact X.sectionsEquiv.apply_symm_apply a

lemma Hom.factor_toSpSections (f : X ⟶ Sp A) :
    X.toSpSections ≫ Sp.map f.spSections = f := by
  apply Hom.ext_spSections
  rw [spSections_comp_map,toSpSections_spSections, RingHom.id_comp]

instance [IsAffine X] : IsIso X.toSpSections := by
  rw [toSpSections,Sp.adj_symm_eq]
  change IsIso (X.toSpecΓ ≫ Spec.map X.sectionsEquiv.symm.toCommRingCatIso.hom)
  infer_instance

end AlgebraicGeometry.Scheme
