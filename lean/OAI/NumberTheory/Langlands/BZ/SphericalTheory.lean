module

public import OAI.NumberTheory.Langlands.BZ.Blocks
public import OAI.NumberTheory.Langlands.SphericalRepresentations

/-!
# Compatibility of induction and spherical vectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open MGL
open scoped TensorProduct

class SphericalTheory (K : Type) [NontriviallyNormedField K] : Prop where
  unramified_iff [LocalFld K] [IsUltrametricDist K] (l : Letter K) :
    l.Unramified ↔ l.rank = 1 ∧ l.toIrr.Spherical
  spherical_prodAt [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}
      (h : a + b = n) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) :
    (prodAt h π τ).Spherical ↔ π.Spherical ∧ τ.Spherical
  fixed_prodAt [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}
      (h : a + b = n) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) :
    ∃ e : ((prodAt h π τ).fixed (maxK n K)) ≃ₗ[ℂ]
        ((π.fixed (maxK a K)) ⊗[ℂ] (τ.fixed (maxK b K))),
      ∀ v, prodEval h π τ 1 v.val =
        TensorProduct.map (π.fixed (maxK a K)).subtype (τ.fixed (maxK b K)).subtype (e v)
  spherical_induce [LocalFld K] [IsUltrametricDist K] (l : List (Irr K)) :
    (induce l).Spherical ↔ ∀ x ∈ l, x.Spherical
  spherical_iff_height [LocalFld K] [IsUltrametricDist K] (x : Irr K)
      (hu : ∀ l ∈ x.support, l.Unramified) :
    x.Spherical ↔ ∀ s ∈ x.blocks, s.ht = 0

abbrev AllSphericalTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], SphericalTheory K

namespace Letter

export SphericalTheory (unramified_iff)

end Letter

export SphericalTheory (spherical_prodAt fixed_prodAt spherical_induce)

namespace Irr

export SphericalTheory (spherical_iff_height)

end Irr

end OAI.NumberTheory.Langlands.BZ
