module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
public import OAI.NumberTheory.Transcendence.Geo.ModSh.BC

/-!
# Restrictions to a closed subscheme

Surjectivity and stalk kernels in the adjoint description.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function TensorProduct

namespace OAI.NumberTheory.Transcendence

lemma IsBC.eq_zero_iff_of_surjective
    {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] {f : M → N}
    (h : IsBC σ f) (hσ : Function.Surjective σ) (x : M) :
    f x = 0 ↔ x ∈ (RingHom.ker σ • ⊤ : Submodule R M) := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  let d : (R ⧸ RingHom.ker σ) ≃ₐ[R] S :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hσ
  rw [← he, map_eq_zero_iff e e.injective, ← LinearMap.ker_tensorProductMk, LinearMap.mem_ker]
  rw [← map_eq_zero_iff (d.toLinearEquiv.rTensor M) (d.toLinearEquiv.rTensor M).injective]
  simp

namespace ModSh.Map

variable {X Y : Scheme.{0}} {i : Y ⟶ X} [IsClosedImmersion i]
  {M : ModSh X.𝒪} {N : ModSh Y.𝒪} {u : Map i.map𝒪 M N}

lemma IsBC.surjective_transpose_closed (h : u.IsBC) (x : X) :
    Function.Surjective (u.transpose x) := by
  have he := (isPush_iff_isClosedEmbedding i.isClosedEmbedding).mp
    (i.map𝒪.isPush_counitMod N)
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hx
    intro z
    obtain ⟨w, hw⟩ := (h y).surjective
      (SurjectiveOnStalks.stalkMap_surjective i y) (i.map𝒪.counitMod N y z)
    exact ⟨w, (he.1 y).injective ((u.counitMod_transpose ..).trans hw)⟩
  · exact fun _ => ⟨0, (he.2 x hx).allEq ..⟩

lemma IsBC.ker_transpose_closed (h : u.IsBC) (x : X) :
    let J : Ideal (X.𝒪 x) := i.ker.stalk x
    LinearMap.ker (u.transpose x) = J • ⊤ := by
  dsimp only
  have he := (isPush_iff_isClosedEmbedding i.isClosedEmbedding).mp
    (i.map𝒪.isPush_counitMod N)
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hx
    ext m
    rw [LinearMap.mem_ker, ← (he.1 y).injective.eq_iff, map_zero, u.counitMod_transpose,
      i.stalk_ker]
    exact (h y).eq_zero_iff_of_surjective (SurjectiveOnStalks.stalkMap_surjective i y) m
  · have hk : i.ker.stalk x = ⊤ := by
      by_contra h'
      have := i.ker.mem_support_iff_stalk_ne_top.mpr h'
      rw [← SetLike.mem_coe, i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq] at this
      contradiction
    rw [hk, Submodule.top_smul]
    exact top_unique (fun _ _ => LinearMap.mem_ker.mpr ((he.2 x hx).allEq ..))

end ModSh.Map
end OAI.NumberTheory.Transcendence
