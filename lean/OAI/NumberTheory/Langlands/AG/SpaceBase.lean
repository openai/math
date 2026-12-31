module

public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Base point
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

variable (k) in
/-- The base algebra. -/
abbrev baseAlg : CommAlgCat.{0} k := CommAlgCat.of k k

def fromBase (A : CommAlgCat.{0} k) : baseAlg k ⟶ A :=
  CommAlgCat.ofHom (Algebra.ofId k A)

lemma fromBase_apply (r : k) : fromBase A r = algebraMap k A r :=
  rfl

lemma fromBase_unique (φ : baseAlg k ⟶ A) : fromBase A = φ :=
  CommAlgCat.hom_ext <| AlgHom.ext fun r => (φ.hom.commutes r).symm

@[simp] lemma fromBase_comp (φ : A ⟶ B) : fromBase A ≫ φ = fromBase B :=
  (fromBase_unique _).symm

@[simp] lemma fromBase_baseAlg : fromBase (baseAlg k) = 𝟙 _ := rfl

namespace Space

variable (k) in
/-- Identification of the point with the spectrum of the base algebra. -/
def ptIso : pt k ≅ Spec (baseAlg k) where
  hom := ⟨fun _ => fromBase _, fun _ _ => fromBase_unique _⟩
  inv := toPt _
  hom_inv_id := rfl
  inv_hom_id := hom_ext fun _ _ => fromBase_unique _

@[simp] lemma ptIso_hom_app (x : pt k A) :
    (ptIso k).hom.app x = fromBase A :=
  rfl

@[simp] lemma ptIso_inv : (ptIso k).inv = toPt _ := rfl

lemma spec_fromBase : Spec.map (fromBase A) = toPt _ ≫ (ptIso k).hom :=
  hom_ext fun _ φ => fromBase_comp φ

end Space
end OAI.NumberTheory.Langlands.AG
