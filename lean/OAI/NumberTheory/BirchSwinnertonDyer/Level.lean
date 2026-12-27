module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Working eventually in the filter of open normal subgroups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Function Filter Topology

namespace OpenNormalSubgroup
open _root_.OpenNormalSubgroup
variable {G : Type*} [Group G] [TopologicalSpace G]

instance : Nonempty (OpenNormalSubgroup G) :=
  ⟨⟨⊤, show (⊤ : Subgroup G).Normal by infer_instance⟩⟩

abbrev quotient (N : OpenNormalSubgroup G) : G →ₜ* G ⧸ N.toSubgroup :=
  ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩

lemma quotient_surjective (N : OpenNormalSubgroup G) : Surjective N.quotient :=
  QuotientGroup.mk'_surjective _

lemma quotient_eq (N : OpenNormalSubgroup G) {x y : G} :
    N.quotient x = N.quotient y ↔ x⁻¹ * y ∈ N :=
  QuotientGroup.eq

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

lemma eventually_subset {s : Set G} (hs : s ∈ 𝓝 1) :
    ∀ᶠ (N : OpenNormalSubgroup G) in atBot, (N : Set G) ⊆ s := by
  obtain ⟨t,ht,ho,h1⟩ := mem_nhds_iff.mp hs
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  filter_upwards [eventually_le_atBot N] with M hM using
    fun _ h => ht (hN (hM h))

variable {ι X : Type*} [TopologicalSpace X] [DiscreteTopology X]

lemma eventually_tuple_finite {f : (ι → G) → X} (hf : Continuous f) :
    ∃ I : Finset ι, ∀ᶠ (N : OpenNormalSubgroup G) in atBot,
      ∀ x y : ι → G, (∀ i ∈ I, N.quotient (x i) = N.quotient (y i)) → f x = f y := by
  have ho : IsOpen {p : (ι → G) × (ι → G) | f p.1 = f (p.1 * p.2)} :=
    (isOpen_discrete (Set.diagonal X)).preimage
      ((hf.comp continuous_fst).prodMk (hf.comp (continuous_fst.mul continuous_snd)))
  obtain ⟨u,v,-,hv,hu,hv1,h⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := 1)) ho (by rintro ⟨x,z⟩ ⟨-,(rfl : z = 1)⟩; simp)
  obtain ⟨I,w,hw,hs⟩ := isOpen_pi_iff.mp hv 1 (hv1 rfl)
  refine ⟨I,?_⟩
  have : ∀ᶠ (N : OpenNormalSubgroup G) in atBot,
      ∀ i ∈ (I : Set ι), (N : Set G) ⊆ w i :=
    (eventually_all_finite I.finite_toSet).mpr fun i hi =>
      eventually_subset ((hw i hi).1.mem_nhds (hw i hi).2)
  filter_upwards [this] with N hN
  intro x y he
  have hv' : x⁻¹ * y ∈ v :=
    hs (fun i hi => hN i hi ((N.quotient_eq).mp (he i hi)))
  have : f x = f (x * (x⁻¹ * y)) := @h (x, x⁻¹ * y) ⟨hu (Set.mem_univ x),hv'⟩
  simpa using this

lemma eventually_tuple {f : (ι → G) → X} (hf : Continuous f) :
    ∀ᶠ (N : OpenNormalSubgroup G) in atBot,
      ∀ x y : ι → G, (∀ i, N.quotient (x i) = N.quotient (y i)) → f x = f y := by
  obtain ⟨I,h⟩ := eventually_tuple_finite hf
  filter_upwards [h] with N hN using fun x y hxy => hN x y (fun i _ => hxy i)

lemma eventually_factor_tuple [Finite ι] {f : (ι → G) → X} (hf : Continuous f) :
    ∀ᶠ (N : OpenNormalSubgroup G) in atBot,
      ∃ g : C(ι → G ⧸ N.toSubgroup, X), ∀ x, f x = g (N.quotient ∘ x) := by
  filter_upwards [eventually_tuple hf] with N hN
  obtain ⟨s,hs⟩ := N.quotient_surjective.hasRightInverse
  exact ⟨⟨fun y => f (s ∘ y), continuous_of_discreteTopology⟩,
    fun x => hN _ _ (fun _ => (hs _).symm)⟩

lemma eventually_factor {f : G → X} (hf : Continuous f) :
    ∀ᶠ (N : OpenNormalSubgroup G) in atBot,
      ∃ g : C(G ⧸ N.toSubgroup, X), ∀ x, f x = g (N.quotient x) := by
  filter_upwards [eventually_factor_tuple (hf.comp (continuous_apply ()))] with N hN
  obtain ⟨g,hg⟩ := hN
  exact ⟨⟨fun y => g (fun _ => y), continuous_of_discreteTopology⟩,
    fun x => hg (fun _ => x)⟩

variable {H : Type*} [Group H] [TopologicalSpace H]

abbrev pull (N : OpenNormalSubgroup G) (φ : H →ₜ* G) : OpenNormalSubgroup H where
  toSubgroup := N.toSubgroup.comap φ.toMonoidHom
  isOpen' := N.isOpen'.preimage φ.continuous

lemma tendsto_pull (φ : H →ₜ* G) (hφ : IsInducing φ) :
    Tendsto (fun N => pull N φ) atBot atBot := by
  refine tendsto_atBot.mpr fun P => ?_
  obtain ⟨s,hs,h⟩ := hφ.isOpen_iff.mp (show IsOpen (P : Set H) from P.isOpen')
  have h1 : (1 : G) ∈ s := by
    rw [← map_one φ]
    exact Set.mem_preimage.mp (by rw [h]; exact P.one_mem)
  filter_upwards [eventually_subset (hs.mem_nhds h1)] with N hN
  intro x hx
  change x ∈ (P : Set H)
  rw [← h]
  exact hN hx

end OpenNormalSubgroup

namespace BSD.Common.CRep
open CategoryTheory

variable {R G H : Type} [CommRing R]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

lemma isOpen_ker [IsTopologicalGroup G] (M : CRep R G) [Finite M] [DiscreteTopology M] :
    IsOpen (M.ρ.ker : Set G) := by
  apply Subgroup.isOpen_of_mem_nhds
  filter_upwards [eventually_all.mpr (eventually_fixed (X := M))] with g hg
  exact LinearMap.ext hg

lemma eventually_le_ker [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (M : CRep R G) [Finite M] [DiscreteTopology M] :
    ∀ᶠ (N : OpenNormalSubgroup G) in atBot, N.toSubgroup ≤ M.ρ.ker :=
  OpenNormalSubgroup.eventually_subset (M.isOpen_ker.mem_nhds (Subgroup.one_mem _))

section Quotient
variable [IsTopologicalGroup G]
    (N : OpenNormalSubgroup G)

abbrev quotientLevel (M : CRep R G) (h : N.toSubgroup ≤ M.ρ.ker) :
    CRep R (G ⧸ N.toSubgroup) :=
  of (QuotientGroup.lift _ M.ρ h) (by
    apply continuous_prod_of_discrete_left.mpr
    intro q
    obtain ⟨g,rfl⟩ := N.quotient_surjective q
    exact continuous_ρ (X := M) continuous_const continuous_id)

lemma res_quotientLevel (M : CRep R G) (h : N.toSubgroup ≤ M.ρ.ker) :
    (M.quotientLevel N h).res N.quotient = M := rfl

abbrev Hom.quotientLevel {X Y : CRep R G} (f : X ⟶ Y) (hX : N.toSubgroup ≤ X.ρ.ker)
    (hY : N.toSubgroup ≤ Y.ρ.ker) :
    X.quotientLevel N hX ⟶ Y.quotientLevel N hY :=
  ⟨f.hom, fun q x => by obtain ⟨g,rfl⟩ := N.quotient_surjective q; exact f.comm g x, f.cont⟩

end Quotient

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
