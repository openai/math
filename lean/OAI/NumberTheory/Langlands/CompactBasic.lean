module

public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Basic conventions on compact groups

* `OAI.MeasureTheory.Langlands.haarProb`: normalized Haar probability measure
* `IsLie`: no small subgroups
* `IsCompactLie`: convenient assumption package
-/

open TopologicalSpace Filter Topology MeasureTheory MeasureTheory.Measure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- No small subgroups. Terminology `IsLie` here intended **for compact groups**,
where we also prove equivalence to admitting a Lie group structure
(real, finite dimensional). Do not infer local compactness or even
continuity of operations from this predicate alone. -/
class IsLie (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  nss : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥

/-- Package of assumptions often available for compact Lie groups.
The `SecondCountableTopology` assumption follows from the others
(as does `T2Space`, by NSS applied to closure of the trivial subgroup). -/
class IsCompactLie (G : Type*) [Group G] [TopologicalSpace G] : Prop extends
    IsTopologicalGroup G, CompactSpace G, T2Space G, IsLie G, SecondCountableTopology G

attribute [instance 80]
  IsCompactLie.toIsTopologicalGroup IsCompactLie.toCompactSpace
  IsCompactLie.toT2Space IsCompactLie.toIsLie IsCompactLie.toSecondCountableTopology

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace IsLie

lemma of_zpow {U : Set G} (u : U ∈ 𝓝 (1 : G))
    (h : ∀ x : G, (∀ n : ℤ, x ^ n ∈ U) → x = 1) : IsLie G :=
  ⟨U, u, fun H hs ↦ H.eq_bot_iff_forall.mpr fun x hx ↦
    h x fun n ↦ hs (H.zpow_mem hx n)⟩

lemma nss_zpow (G : Type*) [Group G] [TopologicalSpace G] [IsLie G] :
    ∃ U ∈ 𝓝 (1 : G), ∀ x : G, (∀ n : ℤ, x ^ n ∈ U) → x = 1 := by
  obtain ⟨U, u, h⟩ := nss (G := G)
  refine ⟨U, u, fun x hx ↦ ?_⟩
  have hsub : (Subgroup.zpowers x : Set G) ⊆ U := by
    rintro _ ⟨n, rfl⟩
    exact hx n
  exact (Subgroup.zpowers x).eq_bot_iff_forall.mp (h _ hsub) x (Subgroup.mem_zpowers x)

lemma of_injective [IsLie H] (f : G →* H)
    (hc : Continuous f) (hi : Function.Injective f) : IsLie G := by
  obtain ⟨U, u, h⟩ := nss_zpow H
  rw [← f.map_one] at u
  refine of_zpow (hc.continuousAt.preimage_mem_nhds u) fun x hx ↦ hi ?_
  rw [map_one]
  exact h (f x) fun n ↦ (map_zpow f x n) ▸ hx n

instance [IsLie G] (H : Subgroup G) : IsLie H :=
  of_injective H.subtype continuous_subtype_val Subtype.val_injective

instance (priority := 100) [DiscreteTopology G] : IsLie G :=
  of_zpow (U := {1}) (by simp) fun x hx ↦ by simpa using hx 1

instance [IsLie G] [IsLie H] : IsLie (G × H) := by
  obtain ⟨U, u, hu⟩ := nss_zpow G
  obtain ⟨V, v, hv⟩ := nss_zpow H
  exact of_zpow (prod_mem_nhds u v) fun x hx ↦
    Prod.ext (hu _ fun n ↦ (hx n).1) (hv _ fun n ↦ (hx n).2)

instance {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsLie (G i)] :
    IsLie (∀ i, G i) := by
  choose U h hn using fun i ↦ nss_zpow (G i)
  have hu : (⋂ i, (fun f : ∀ i, G i ↦ f i) ⁻¹' U i) ∈ 𝓝 1 :=
    iInter_mem.mpr fun i ↦ (continuous_apply i).continuousAt.preimage_mem_nhds (h i)
  exact of_zpow hu fun x hx ↦ funext fun i ↦ hn i _ fun n ↦ Set.mem_iInter.mp (hx n) i
variable (G) [IsTopologicalGroup G] [IsLie G]

lemma t2Space : T2Space G := by
  obtain ⟨U, u, h⟩ := nss_zpow G
  refine IsTopologicalGroup.t2Space_of_one_sep fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := not_forall.mp (mt (h x) hx)
  exact ⟨_, (continuous_id.zpow n).continuousAt.preimage_mem_nhds
    (by simpa using u), hn⟩

lemma isCompactLie [CompactSpace G] : IsCompactLie G := by
  have := t2Space G
  obtain ⟨U, u, h⟩ := nss_zpow G
  have dis : Disjoint {(1 : G)} (interior U)ᶜ := by
    simpa using mem_interior_iff_mem_nhds.mpr u
  obtain ⟨f, hf, hf', -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isOpen_interior.isClosed_compl dis
  let F (n : ℤ) : C(G, C(G, ℝ)) :=
    ContinuousMap.curry ⟨_, f.continuous.comp ((continuous_snd.mul continuous_fst).zpow n)⟩
  have cont : Continuous (fun x n ↦ F n x) := continuous_pi fun n ↦ (F n).continuous
  have inj : Function.Injective (fun x n ↦ F n x) := by
    intro x y e
    refine inv_mul_eq_one.mp (h (x⁻¹ * y) fun n ↦ interior_subset ?_)
    by_contra hn
    have en : f ((x⁻¹ * x) ^ n) = f ((x⁻¹ * y) ^ n) :=
      congrArg (fun p : C(G, ℝ) ↦ p x⁻¹) (congrFun e n)
    rw [inv_mul_cancel, one_zpow, hf (by rfl), hf' hn] at en
    exact zero_ne_one en
  have := (cont.isClosedEmbedding inj).isEmbedding.metrizableSpace
  exact {}

end IsLie

namespace IsCompactLie

instance [IsCompactLie G] [IsCompactLie H] : IsCompactLie (G × H) :=
  IsLie.isCompactLie _

instance {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsCompactLie (G i)] :
    IsCompactLie (∀ i, G i) :=
  IsLie.isCompactLie _

instance [IsCompactLie G] (H : Subgroup G) [hc : IsClosed (H : Set G)] : IsCompactLie H := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  exact IsLie.isCompactLie _

end IsCompactLie

end OAI.NumberTheory.Langlands
