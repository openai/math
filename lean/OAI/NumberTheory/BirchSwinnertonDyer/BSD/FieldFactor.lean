module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Factoring through finite quotients
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.GalAbs

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.exists_factor_of_surjective
    {G H M : Type*} [Group G] [Group H] [Monoid M]
    (f : G →* H) (hf : Function.Surjective f)
    (g : G →* M) (h : f.ker ≤ g.ker) :
    ∃ t : H →* M, g = t.comp f := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  refine ⟨(QuotientGroup.lift _ g h).comp e.symm, MonoidHom.ext fun x => ?_⟩
  change g x = QuotientGroup.lift _ g h (e.symm (e x))
  rw [e.symm_apply_apply, QuotientGroup.lift_mk]

theorem quotient_openKer [Normal K E] [FiniteDimensional K E]
    (i : E →ₐ[K] AlgebraicClosure K) :
    IsOpen ((quotient i).ker : Set (GalAbs K)) :=
  (isOpen_discrete ({1} : Set Gal(E/K))).preimage (quotient i).continuous

theorem mem_quotient_ker [Normal K E] (i : E →ₐ[K] AlgebraicClosure K)
    (σ : GalAbs K) :
    σ ∈ (quotient i).ker ↔ ∀ x, σ (i x) = i x := by
  change quotient i σ = 1 ↔ _
  constructor
  · intro h x
    rw [← quotient_apply, h]
    rfl
  · intro h
    exact AlgEquiv.ext fun x => i.injective ((quotient_apply i σ x).trans (h x))

theorem quotient_ker_val (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] :
    (quotient L.val).ker = L.fixingSubgroup := by
  ext σ
  rw [mem_quotient_ker, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x x.2⟩

section

variable [Normal K E]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.normal_embedding_trans {L : Type*} [Field L] [Algebra K L]
    (i j : E →ₐ[K] L) : ∃ σ : Gal(E/K), ∀ x, i (σ x) = j x :=
  letI := i.toRingHom.toAlgebra
  haveI : IsScalarTower K E L :=
    .of_algebraMap_eq (fun x => (i.commutes x).symm)
  ⟨AlgEquiv.ofBijective (j.restrictNormal E) (Algebra.IsAlgebraic.algHom_bijective _),
    j.restrictNormal_commutes E⟩

theorem quotient_conj (i j : E →ₐ[K] AlgebraicClosure K) :
    ∃ σ : Gal(E/K), ∀ τ, quotient i τ = σ * quotient j τ * σ⁻¹ := by
  obtain ⟨σ, hσ⟩ := normal_embedding_trans i j
  refine ⟨σ, fun τ => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext x
  apply i.injective
  change i (quotient i τ (σ x)) = i (σ (quotient j τ x))
  rw [quotient_apply, hσ, hσ, quotient_apply]

theorem quotient_ker_eq (i j : E →ₐ[K] AlgebraicClosure K) :
    (quotient i).ker = (quotient j).ker := by
  obtain ⟨σ, hσ⟩ := quotient_conj i j
  ext τ
  change quotient i τ = 1 ↔ quotient j τ = 1
  rw [hσ]
  exact (map_eq_one_iff (MulAut.conj σ) (MulAut.conj σ).injective)

end

variable [CharZero K]

theorem exists_quotient_ker_subset {s : Set (GalAbs K)} (hs : s ∈ 𝓝 1) :
    ∃ L : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      ((quotient L.val).ker : Set (GalAbs K)) ⊆ s := by
  obtain ⟨L, hL⟩ :=
    (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois s).mp hs
  exact ⟨L, by rw [quotient_ker_val]; exact hL⟩

theorem exists_quotient_ker_le (S : Subgroup (GalAbs K)) (hS : IsOpen (S : Set (GalAbs K))) :
    ∃ L : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      (quotient L.val).ker ≤ S :=
  exists_quotient_ker_subset (hS.mem_nhds S.one_mem)

theorem exists_factor {M : Type*} [Monoid M] (τ : GalAbs K →* M)
    (hτ : IsOpen (τ.ker : Set (GalAbs K))) :
    ∃ (L : FiniteGaloisIntermediateField K (AlgebraicClosure K)) (τ' : Gal(L/K) →* M),
      τ = τ'.comp (quotient L.val).toMonoidHom := by
  obtain ⟨L, hL⟩ := exists_quotient_ker_le _ hτ
  exact ⟨L, exists_factor_of_surjective _ (quotient_surjective _) τ hL⟩



theorem fixingSubgroup_fixedField (S : Subgroup (GalAbs K)) (hS : IsOpen (S : Set (GalAbs K))) :
    (IntermediateField.fixedField S).fixingSubgroup = S :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨S, S.isClosed_of_isOpen hS⟩

theorem finite_fixedField (S : Subgroup (GalAbs K)) (hS : IsOpen (S : Set (GalAbs K))) :
    FiniteDimensional K (IntermediateField.fixedField S) := by
  rw [← InfiniteGalois.isOpen_iff_finite, fixingSubgroup_fixedField S hS]
  exact hS

theorem exists_quotient_ker_eq (S : Subgroup (GalAbs K)) [S.Normal]
    (hS : IsOpen (S : Set (GalAbs K))) :
    ∃ L : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      (quotient L.val).ker = S := by
  have := finite_fixedField S hS
  exact ⟨{ toIntermediateField := IntermediateField.fixedField S }, by
    rw [quotient_ker_val]; exact fixingSubgroup_fixedField S hS⟩

end BSD.GalAbs

end OAI.NumberTheory.BirchSwinnertonDyer
