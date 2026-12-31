module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Sigma-compact containers
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open Topology TopologicalSpace Set

private theorem transfer {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (e : X ≃ᵐ Y) : StandardBorelSpace X := by
  let := upgradeStandardBorel Y
  let : TopologicalSpace X := induced e inferInstance
  refine ⟨⟨inferInstance, ⟨?_⟩, e.toEquiv.polishSpace_induced⟩⟩
  rw [borel_comap, ← BorelSpace.measurable_eq]
  exact e.measurableEmbedding.comap_eq.symm

private theorem sigma_meas {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {s : Set X} (h : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨_, hc, rfl⟩ := h
  exact MeasurableSet.iUnion fun n => (hc n).isClosed.measurableSet

theorem standard_sigma (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] [SigmaCompactSpace X] : StandardBorelSpace X := by
  let := metrizableSpaceMetric X
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  have hm : MeasurableSet (range f) := sigma_meas (by
    rw [← image_univ]; exact isSigmaCompact_univ.image hf.continuous)
  have := hm.standardBorel
  exact transfer hf.toHomeomorph.toMeasurableEquiv

open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Container subgroup. -/
structure Basin (K : Set G) where
  group : Subgroup G
  sub : K ⊆ group
  sigma : IsSigmaCompact (group : Set G)

variable {K : Set G}

omit [MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem basin (hc : IsCompact K) : Nonempty (Basin K) := by
  let L := K ∪ K⁻¹
  have hi : L⁻¹ = L := by rw [show L = K ∪ K⁻¹ from rfl]; simp [union_comm]
  let H : Subgroup G :=
    { carrier := ⋃ n : ℕ, L ^ n
      one_mem' := mem_iUnion.mpr ⟨0, by simp⟩
      mul_mem' := by
        intro x y hx hy
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        obtain ⟨m, hm⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨n + m, by rw [pow_add]; exact mul_mem_mul hn hm⟩
      inv_mem' := by
        intro x hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        refine mem_iUnion.mpr ⟨n, ?_⟩
        rw [← mem_inv, ← inv_pow, hi]
        exact hn }
  exact ⟨{
    group := H
    sub := fun x hx => mem_iUnion.mpr ⟨1, by rw [pow_one]; exact Or.inl hx⟩
    sigma := by
      refine ⟨fun n => L ^ n, ?_, rfl⟩
      intro n
      change IsCompact (L ^ n)
      induction n with
      | zero =>
        rw [pow_zero]
        exact isCompact_singleton
      | succ n ih => rw [pow_succ]; exact ih.mul (hc.union hc.inv) }⟩

namespace Basin

variable (B : Basin K)

scoped instance : SigmaCompactSpace B.group :=
  isSigmaCompact_iff_sigmaCompactSpace.mp B.sigma

scoped instance : MetrizableSpace B.group :=
  inferInstanceAs (MetrizableSpace (B.group : Set G))

scoped instance : SecondCountableTopology B.group :=
  inferInstance

scoped instance : StandardBorelSpace B.group :=
  standard_sigma _

omit [IsTopologicalGroup G] in
theorem include_meas : MeasurableEmbedding B.group.subtype :=
  .subtype_coe (sigma_meas B.sigma)

end Basin
end OAI.CategoryTheory.Langlands.Fishing
