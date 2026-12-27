module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Absolute Galois groups and restriction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Filter Topology

variable {K L : Type*} [Field K] [Field L]

section Topology

lemma countable_field_ext (K : Type*) [Field K] [Countable K]
    (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] : Countable L :=
  Set.countable_univ_iff.mp ((Algebraic.countable K L).mono
    (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _))

lemma countable_numberField (K : Type*) [Field K] [NumberField K] : Countable K :=
  countable_field_ext ℚ K

instance [NumberField K] : Countable (AlgebraicClosure K) :=
  letI := countable_numberField K
  countable_field_ext K _

variable [Algebra K L]

lemma gal_eventually_eq [Algebra.IsIntegral K L] (σ : Gal(L/K)) (x : L) :
    ∀ᶠ τ in 𝓝 σ, τ x = σ x := by
  have h : Tendsto (σ⁻¹ * ·) (𝓝 σ) (𝓝 1) := by
    simpa using! (continuous_const.mul continuous_id :
      Continuous (σ⁻¹ * ·)).tendsto σ
  filter_upwards [h.eventually (gal_eventually_one x)] with τ hτ
  simpa using congrArg σ hτ

lemma gal_continuous_eval [Algebra.IsIntegral K L] [TopologicalSpace L] (x : L) :
    Continuous (fun σ : Gal(L/K) => σ x) :=
  continuous_iff_continuousAt.mpr fun σ => tendsto_const_nhds.congr'
    (EventuallyEq.symm (gal_eventually_eq σ x))
lemma gal_secondCountable (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [Countable L] :
    SecondCountableTopology Gal(L/K) := by
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  let f : Gal(L/K) → (L → L) := fun σ x => σ x
  have : Continuous f := continuous_pi (fun x => gal_continuous_eval x)
  exact (this.isClosedEmbedding DFunLike.coe_injective).isEmbedding.secondCountableTopology

end Topology

instance [NumberField K] : SecondCountableTopology (GalAbs K) :=
  gal_secondCountable _ _

section Embeddings
variable {M : Type*} [Field M] [Algebra K L] [Algebra K M]

lemma embedding_injective (i : L →ₐ[K] M) : Function.Injective i := i.injective

lemma exists_gal_precomp [Normal K L] (i j : L →ₐ[K] M) :
    ∃ σ : Gal(L/K), ∀ x, i (σ x) = j x := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq (fun x => (i.commutes x).symm)
  exact ⟨j.restrictNormal' L, j.restrictNormal_commutes L⟩

lemma exists_gal_postcomp [Normal K M] (i j : L →ₐ[K] M) :
    ∃ σ : Gal(M/K), ∀ x, σ (i x) = j x := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq (fun x => (i.commutes x).symm)
  exact ⟨AlgEquiv.ofBijective (j.liftNormal M) (AlgHom.normal_bijective K M M _),
    j.liftNormal_commutes M⟩

end Embeddings

namespace GalAbs
variable [Algebra K L]

lemma restrict_conj (i j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (σ : GalAbs K) (h : ∀ x, j (σ x) = i x) (τ : GalAbs L) :
    restrict j τ = σ * restrict i τ * σ⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  exact AlgEquiv.ext fun x => embedding_injective j <| by
    rw [AlgEquiv.mul_apply, restrict_apply, h, AlgEquiv.mul_apply, h, restrict_apply]

variable [Algebra.IsAlgebraic K L]
lemma lift_surjective (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    Function.Surjective i := by
  let j := IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)
  obtain ⟨σ,h⟩ := exists_gal_precomp i j.symm.toAlgHom
  exact fun x => ⟨_, (h (j x)).trans (j.symm_apply_apply x)⟩

def liftEquiv (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
  AlgEquiv.ofBijective i ⟨i.injective,lift_surjective i⟩

lemma liftEquiv_apply (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (x) :
    liftEquiv i x = i x := rfl

/-- For an algebraic extension, the embedding associated to a prolongation. -/
def embedding (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    L →ₐ[K] AlgebraicClosure K :=
  (liftEquiv i).symm.toAlgHom.comp (IsScalarTower.toAlgHom K L _)

lemma embedding_commutes (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (x) :
    i (embedding i x) = algebraMap _ _ x :=
  (liftEquiv i).apply_symm_apply _

lemma restrict_injective (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    Function.Injective (restrict i) := by
  intro σ τ h
  ext x
  obtain ⟨x,rfl⟩ := lift_surjective i x
  rw [← restrict_apply, ← restrict_apply, h]

lemma embedding_surjective :
    Function.Surjective (embedding (K := K) (L := L)) := by
  intro j
  obtain ⟨σ,h⟩ := exists_gal_postcomp j (embedding (lift K L))
  let i := (lift K L).comp σ.toAlgHom
  refine ⟨i, AlgHom.ext fun x => embedding_injective i ?_⟩
  rw [embedding_commutes]
  exact ((congrArg (lift K L) (h x)).trans (embedding_commutes _ _)).symm

lemma restrict_embedding (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (τ : GalAbs L) (x) :
    restrict i τ (embedding i x) = embedding i x :=
  embedding_injective i <| by rw [restrict_apply, embedding_commutes, AlgEquiv.commutes]

lemma mem_range_restrict (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (σ : GalAbs K) :
    σ ∈ (restrict i).range ↔ ∀ x, σ (embedding i x) = embedding i x := by
  constructor
  · rintro ⟨τ,rfl⟩
    exact restrict_embedding i τ
  intro h
  let τ : GalAbs L :=
    { ((liftEquiv i).symm.trans (σ.trans (liftEquiv i))).toRingEquiv with
      commutes' := fun x => (congrArg i (h x)).trans (embedding_commutes i x) }
  refine ⟨τ,AlgEquiv.ext fun x => embedding_injective i ?_⟩
  refine (restrict_apply i τ x).trans ?_
  change i (σ ((liftEquiv i).symm (liftEquiv i x))) = _
  rw [AlgEquiv.symm_apply_apply]

lemma range_restrict (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (restrict i).range = (embedding i).fieldRange.fixingSubgroup := by
  ext σ
  rw [mem_range_restrict, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact h x
  · exact fun h x => h _ ⟨x,rfl⟩
/-- Left cosets of the restriction image are indexed by embeddings. -/
def cosetEquiv (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (GalAbs K ⧸ (restrict i).range) ≃ (L →ₐ[K] AlgebraicClosure K) := by
  let f (σ : GalAbs K) := σ.toAlgHom.comp (embedding i)
  have h (σ τ : GalAbs K) :
      (QuotientGroup.leftRel (restrict i).range) σ τ ↔ f σ = f τ := by
    rw [QuotientGroup.leftRel_apply, mem_range_restrict]
    constructor
    · intro h
      ext x
      change σ (embedding i x) = τ _
      simpa using (congrArg σ (h x)).symm
    · intro h x
      have hx : σ (embedding i x) = τ (embedding i x) := DFunLike.congr_fun h x
      rw [AlgEquiv.mul_apply, ← hx]
      simp
  refine Equiv.ofBijective (Quotient.lift f fun σ τ => (h σ τ).mp) ⟨?_,?_⟩
  · rintro ⟨σ⟩ ⟨τ⟩ hστ
    exact Quotient.sound ((h σ τ).mpr hστ)
  · intro j
    obtain ⟨σ,hσ⟩ := exists_gal_postcomp (embedding i) j
    exact ⟨⟦σ⟧, AlgHom.ext hσ⟩

lemma cosetEquiv_mk (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (σ : GalAbs K) :
    cosetEquiv i (σ : GalAbs K ⧸ (restrict i).range) =
      σ.toAlgHom.comp (embedding i) := rfl
lemma restrict_isClosedEmbedding [PerfectField L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    IsClosedEmbedding (restrict i) :=
  (restrict i).continuous.isClosedEmbedding (restrict_injective i)

omit [Algebra.IsAlgebraic K L]
variable [FiniteDimensional K L]

lemma index_range_restrict [Algebra.IsSeparable K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (restrict i).range.index = Module.finrank K L := by
  rw [Subgroup.index, Nat.card_congr (cosetEquiv i), Nat.card_eq_fintype_card,
    AlgHom.card]

lemma isOpen_range_restrict (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    IsOpen ((restrict i).range : Set (GalAbs K)) := by
  have : FiniteDimensional K (embedding i).fieldRange :=
    FiniteDimensional.of_surjective
      (embedding i).equivFieldRange.toAlgHom.toLinearMap
      (embedding i).equivFieldRange.surjective
  rw [range_restrict]
  exact IntermediateField.fixingSubgroup_isOpen _

lemma restrict_isOpenEmbedding [PerfectField L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    IsOpenEmbedding (restrict i) :=
  ⟨(restrict_isClosedEmbedding i).isEmbedding, isOpen_range_restrict i⟩

end GalAbs

lemma norm_le_one_of_integral_int {F : Type*} [NormedField F] [IsUltrametricDist F]
    {x : F} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (hx.tower_top (A := LocalInt F))
  exact y.2

namespace FPlace

open scoped LocalNorm
variable {k : Type} [Field k] [NumberField k] [Places k]
lemma loc_apply (v : FPlace k) (σ : GalAbs v.Completion) (x : AlgebraicClosure k) :
    v.prolong (v.loc σ x) = σ (v.prolong x) :=
  GalAbs.restrict_apply v.prolong σ x

lemma eventually_prolong_le_one (x : AlgebraicClosure k) :
    ∀ᶠ v : FPlace k in cofinite, ‖v.prolong x‖ ≤ 1 := by
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R := k) x).restrictScalars ℚ)
  obtain ⟨n,hn,hx⟩ := hx.exists_integral_multiple
  have hev : ∀ᶠ n' : ℕ in cofinite, n.natAbs < n' := by
    rw [Nat.cofinite_eq_atTop]
    exact eventually_gt_atTop _
  have ht : Tendsto (fun v : FPlace k => (v.p : ℕ)) cofinite cofinite :=
    Subtype.val_injective.tendsto_cofinite.comp tendsto_p
  filter_upwards [ht.eventually hev] with v hv
  have H : ‖(n : ℚ_[v.p])‖ = 1 := by
    refine le_antisymm (Padic.norm_int_le_one _) (not_lt.mp fun h => hv.not_ge ?_)
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    simpa using Int.natAbs_dvd_natAbs.mpr (Padic.norm_intCast_lt_one_iff.mp h)
  have h := norm_le_one_of_integral_int (hx.map v.prolong)
  rw [map_zsmul, zsmul_eq_mul, norm_mul,
    ← map_intCast (algebraMap v.Completion (AlgebraicClosure v.Completion)),
    norm_algebraMap, norm_one, mul_one,
    ← map_intCast (algebraMap ℚ_[v.p] v.Completion),
    norm_algebraMap, norm_one, mul_one, H, one_mul] at h
  exact h
lemma eventually_prolong_eq_one {x : AlgebraicClosure k} (hx : x ≠ 0) :
    ∀ᶠ v : FPlace k in cofinite, ‖v.prolong x‖ = 1 := by
  filter_upwards [eventually_prolong_le_one x, eventually_prolong_le_one x⁻¹] with v h h'
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero _).mpr hx))] at h'
  exact le_antisymm h h'

lemma eventually_inertia_fix (x : AlgebraicClosure k) :
    ∀ᶠ v : FPlace k in cofinite, ∀ σ ∈ v.inertia, σ x = x := by
  let S := (Set.range (fun σ : GalAbs k => σ x)) \ {x}
  have hS : S.Finite := by
    let : TopologicalSpace (AlgebraicClosure k) := ⊥
    have : DiscreteTopology (AlgebraicClosure k) := ⟨rfl⟩
    exact (isCompact_range (gal_continuous_eval x)).finite_of_discrete.sdiff
  have hev : ∀ᶠ v : FPlace k in cofinite, ∀ y ∈ S, ‖v.prolong (y - x)‖ = 1 :=
    (eventually_all_finite hS).mpr fun y hy =>
      eventually_prolong_eq_one (sub_ne_zero.mpr hy.2)
  filter_upwards [hev, eventually_prolong_le_one x] with v hv hx σ hσ
  obtain ⟨τ,hτ,hτσ⟩ := hσ
  change v.loc τ = σ at hτσ
  subst σ
  by_contra ne
  specialize hv (v.loc τ x) ⟨⟨_, rfl⟩,ne⟩
  rw [map_sub, loc_apply] at hv
  exact (hτ _ hx).ne hv
lemma tendsto_inertia (f : FPlace k → GalAbs k)
    (hf : ∀ v, f v ∈ v.inertia) :
    Tendsto f cofinite (𝓝 1) :=
  tendsto_gal_one f fun x =>
    (eventually_inertia_fix x).mono fun v hv => hv _ (hf v)

lemma eventually_inertia_subset {s : Set (GalAbs k)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ v : FPlace k in cofinite, (v.inertia : Set (GalAbs k)) ⊆ s := by
  have H (v : FPlace k) :
      ∃ σ ∈ v.inertia, σ ∈ s → (v.inertia : Set (GalAbs k)) ⊆ s := by
    by_cases h : (v.inertia : Set (GalAbs k)) ⊆ s
    · exact ⟨1, v.inertia.one_mem, fun _ => h⟩
    · obtain ⟨σ,hσ,hn⟩ := Set.not_subset.mp h
      exact ⟨σ,hσ,fun h => (hn h).elim⟩
  choose f hf h using H
  filter_upwards [(tendsto_inertia f hf).eventually (eventually_mem_set.mpr hs)] with v hv
  exact h v hv

/-- Unramified outside finitely many places. -/
lemma eventually_inertia_le {H : Subgroup (GalAbs k)} (hH : IsOpen (H : Set (GalAbs k))) :
    ∀ᶠ v : FPlace k in cofinite, v.inertia ≤ H :=
  eventually_inertia_subset (hH.mem_nhds H.one_mem)

end FPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
