module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffCoeff.AffRaw
import OAI.NumberTheory.Langlands.Fpqc

/-! # Affine presentations and their maps -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG
open AffCoeff (ring ring_comp)

structure Plot (X : Spc) where
  A : Type
  [inst : CommRing A]
  x : spec A ⟶ X
  [iso : IsIso x]

attribute [instance] Plot.inst Plot.iso

lemma spec_eq (A : CommAlgCat.{0} ℤ) : spec A = Spec A :=
  congrArg Spec (congrArg (@CommAlgCat.of ℤ _ A _) (Subsingleton.elim _ _))

namespace Plot

open NumberTheory.Langlands

variable {X Y Z : Spc}

lemma exists_of (h : IsAffine X) : Nonempty (Plot X) := by
  obtain ⟨A,⟨e⟩⟩ := h
  rw [← spec_eq A] at e
  exact ⟨⟨A,e.hom⟩⟩

lemma affine (p : Plot X) : IsAffine X :=
  ⟨_,⟨asIso p.x⟩⟩

variable (p : Plot X) (q : Plot Y) (r : Plot Z)

def ringMap (f : Y ⟶ X) : p.A →+* q.A := ring (q.x ≫ f ≫ inv p.x)

lemma w (f : Y ⟶ X) :
    q.x ≫ f = sp (p.ringMap q f) ≫ p.x := by rw [ringMap, AffCoeff.sp_ring]; simp

lemma unique (f : Y ⟶ X) (a : p.A →+* q.A) (h : q.x ≫ f = sp a ≫ p.x) :
    p.ringMap q f = a :=
  congrArg ring ((cancel_mono p.x).mp ((p.w q f).symm.trans h))

lemma id : p.ringMap p (𝟙 _) = .id _ := p.unique p _ _ rfl

lemma comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    p.ringMap r (g ≫ f) = (q.ringMap r g).comp (p.ringMap q f) := by
  apply unique
  rw [← Category.assoc,q.w,Category.assoc,p.w]
  rfl

variable {K : Type} [CommRing K]

abbrev base (f : X ⟶ spec K) := ring (p.x ≫ f)

lemma base_comp (f : X ⟶ spec K) (g : Y ⟶ X) :
    q.base (g ≫ f) = (p.ringMap q g).comp (p.base f) :=
  (congrArg ring (congrArg (· ≫ f) (p.w q g))).trans
    (ring_comp (sp (p.ringMap q g)) (p.x ≫ f))

open CommRingCat (ofHom)

lemma pushout (a : Z ⟶ X) (b : Z ⟶ Y) (f : X ⟶ spec K) (g : Y ⟶ spec K)
    (sq : IsPullback a b f g) :
    IsPushout (ofHom (p.base f)) (ofHom (q.base g))
      (ofHom (p.ringMap r a)) (ofHom (q.ringMap r b)) := by
  have h : IsPullback (sp (p.ringMap r a)) (sp (q.ringMap r b))
      (sp (p.base f)) (sp (q.base g)) := by
    simp only [base,ringMap,AffCoeff.sp_ring]
    apply sq.of_iso (asIso r.x).symm (asIso p.x).symm (asIso q.x).symm (.refl _) <;>
      simp
  exact h.of_spec.cr

end Plot
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
