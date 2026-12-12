module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Line

/-!
# Global sections of affine space
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Function

variable {R ι : Type} [CommRing R] [Finite ι]

def evalΓ (A : SchFT R) (z : ι → Γ(A.X, ⊤)) : MvPolynomial ι R →+* Γ(A.X, ⊤) :=
  MvPolynomial.eval₂Hom (Sp.adj A.π) z

private local instance {A B : Scheme.{0}} (f : A ⟶ B) [IsIso f] : IsIso f.appTop :=
  inferInstanceAs (IsIso (Scheme.Γ.map f.op))

lemma evalΓ_affSpace_bijective :
    Bijective (evalΓ (SFT.affSpace ι (Sp R)) (AffineSpace.coord (Sp R))) := by
  have h := ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso _).inv ≫ (AffineSpace.SpecIso ι (.of R)).hom.appTop)
  rw [AffineSpace.SpecIso_hom_appTop, Iso.inv_hom_id_assoc] at h
  exact h

variable {A : SchFT R}

lemma evalΓ_comp (f : A ⟶ SFT.affSpace ι (Sp R)) :
    evalΓ A f.affCoord =
    f.hom.appTop.hom.comp (evalΓ _ (AffineSpace.coord (Sp R))) := by
  unfold evalΓ
  ext
  · simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_C]
    rw [← f.over,Sp.adj_comp]
  · simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X']
    rfl

lemma evalΓ_bijective (f : A ⟶ SFT.affSpace ι (Sp R)) [IsIso f] :
    Bijective (evalΓ A f.affCoord) := by
  rw [evalΓ_comp]
  exact (ConcreteCategory.bijective_of_isIso f.hom.appTop).comp evalΓ_affSpace_bijective

lemma closedImmersion_iff_evalΓ (f : A ⟶ SFT.affSpace ι (Sp R)) :
    IsClosedImmersion f.hom ↔ IsAffine A.X ∧ Function.Surjective (evalΓ A f.affCoord) := by
  rw [evalΓ_comp]
  constructor
  · intro hf
    obtain ⟨a,h⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine f.hom
    exact ⟨a,h.comp evalΓ_affSpace_bijective.surjective⟩
  · rintro ⟨a,h⟩
    exact .of_surjective_of_isAffine _ (Function.Surjective.of_comp h)

end OAI.AlgebraicGeometry.ZilberPink.AG
