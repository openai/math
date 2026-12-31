module

public import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Geometry of relative affine space
-/

public section

namespace OAI.NumberTheory.Langlands.AG.AffSpace
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}

/-- Base change square for any map into an affine. -/
lemma isPullback_spec (f : X ⟶ Spec A) (ι : Type) :
    IsPullback (map f ι ≫ inv (ofSpec A ι)) (π X ι) (Spec.map (polyMap A ι)) f :=
  (isPullback f ι).paste_horiz (.of_horiz_isIso
    (show CommSq (inv (ofSpec A ι)) (π (Spec A) ι) _ (𝟙 _) from
      ⟨by simp [← ofSpec_π]⟩))

variable (X) (ι : Type)

lemma affine_π : Affine (π X ι) :=
  (affine_spec _).base (isPullback_spec (toPt X ≫ (ptIso k).hom) ι)

instance scheme [IsScheme X] : IsScheme (AffSpace X ι) :=
  (affine_π X ι).representable.scheme

lemma flat_π : Flat (π X ι) := by
  refine Locally.base ?_ (isPullback_spec (toPt X ≫ (ptIso k).hom) ι)
  apply locally_spec.mpr
  change RingHom.Flat (algebraMap (baseAlg k) (MvPolynomial ι (baseAlg k)))
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

lemma smooth_π [Finite ι] : Smooth (π X ι) := by
  refine Locally.base ?_ (isPullback_spec (toPt X ≫ (ptIso k).hom) ι)
  apply locally_spec.mpr
  change RingHom.Smooth (algebraMap (baseAlg k) (MvPolynomial ι (baseAlg k)))
  exact RingHom.smooth_algebraMap.mpr {}

end OAI.NumberTheory.Langlands.AG.AffSpace
