module

public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains

/-!
# Spectrum homeomorphism of an affinoid domain
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom

open Set

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable {U : Set (Berk A)} {f : A →ₐ[K] B}

lemma map_nhds (h : IsDom U f) {y : Berk B} (hu : U ∈ nhds (Berk.map f y)) :
    Filter.map (Berk.map f) (nhds y) = nhds (Berk.map f y) := by
  rw [h.isClosedEmbedding.isEmbedding.map_nhds_eq, h.range, nhdsWithin_eq_nhds.mpr hu]

lemma image_mem_nhds (h : IsDom U f) {y : Berk B} (hu : U ∈ nhds (Berk.map f y))
    {V : Set (Berk B)} (hv : V ∈ nhds y) :
    Berk.map f '' V ∈ nhds (Berk.map f y) := by
  rw [← h.map_nhds hu]
  exact Filter.image_mem_map hv

def homeomorph (h : IsDom U f) : Berk B ≃ₜ U :=
  h.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.range)

@[simp] lemma homeomorph_apply (h : IsDom U f) (y) :
    (h.homeomorph y : Berk A) = Berk.map f y := rfl

@[simp] lemma map_homeomorph_symm (h : IsDom U f) (x : U) :
    Berk.map f (h.homeomorph.symm x) = x :=
  congrArg Subtype.val (h.homeomorph.apply_symm_apply x)

end OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom
