module

public import OAI.NumberTheory.Langlands.GaloisMap

/-! Restriction to a normal extension via a fixed embedding. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Topology

namespace OAI.NumberTheory.Langlands

namespace AbsGal

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Normal K L]

omit [Normal K L] in
private lemma continuous_res (i : L →ₐ[K] AlgClosure K) (r : AbsGal K →* Gal(L/K))
    (hr : ∀ σ x, i (r σ x) = σ (i x)) : Continuous r := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp hs
  let E' := E.map i
  have : FiniteDimensional K E' := (E.equivMap i).toLinearEquiv.finiteDimensional
  change r ⁻¹' s ∈ 𝓝 (1 : AbsGal K)
  filter_upwards [E'.fixingSubgroup_isOpen.mem_nhds E'.fixingSubgroup.one_mem] with σ hσ
  apply hE
  change r σ ∈ E.fixingSubgroup
  change σ ∈ E'.fixingSubgroup at hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  exact i.injective ((hr _ _).trans (hσ _ ⟨x,hx,rfl⟩))

/-- Restriction from the absolute Galois group. -/
@[no_expose] def res (i : L →ₐ[K] AlgClosure K) : AbsGal K →ₜ* Gal(L/K) :=
  letI := i.toRingHom.toAlgebra
  haveI : IsScalarTower K L (AlgClosure K) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  ⟨AlgEquiv.restrictNormalHom L, continuous_res i _ fun σ x ↦
    σ.restrictNormal_commutes L x⟩

lemma map_res (i : L →ₐ[K] AlgClosure K) (σ : AbsGal K) (x : L) :
    i (res i σ x) = σ (i x) :=
  letI := i.toRingHom.toAlgebra
  haveI : IsScalarTower K L (AlgClosure K) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  σ.restrictNormal_commutes L x

lemma res_surjective (i : L →ₐ[K] AlgClosure K) : Function.Surjective (res i) :=
  letI := i.toRingHom.toAlgebra
  haveI : IsScalarTower K L (AlgClosure K) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  AlgEquiv.restrictNormalHom_surjective (AlgClosure K)

/-- Independence of embedding up to inner conjugation. -/
lemma res_conjugate (i j : L →ₐ[K] AlgClosure K) :
    ∃ g : Gal(L/K), ∀ σ, res i σ = g * res j σ * g⁻¹ := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgClosure K) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  let g := j.restrictNormal' L
  have hg (x) : i (g x) = j x := j.restrictNormal_commutes L x
  refine ⟨g, fun σ ↦ (eq_mul_inv_iff_mul_eq.mpr ?_)⟩
  ext x
  apply i.injective
  change i (res i σ (g x)) = i (g (res j σ x))
  rw [map_res, hg, hg, map_res]

end AbsGal
end OAI.NumberTheory.Langlands
