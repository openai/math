module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRLaunch
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Sets of zero Hausdorff measure in charts

API for `Atlas.Null` (used for observer launch sets; see `Global.R.Launch`).
Work locally; assemble via countable subcovers; push through C¹ maps
(`Plot.null_image`) by local Lipschitz bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace

theorem countable_pieces_of_lindelof {E : Type} [TopologicalSpace E]
    {s : Set E} (h : IsLindelof s) {P : Set E → Prop}
    (loc : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, P t) :
    ∃ (ι : Type) (_ : Countable ι) (t : ι → Set E), s ⊆ (⋃ i, t i) ∧ ∀ i, P (t i) := by
  choose v hv hP using loc
  obtain ⟨a, ha, hcov⟩ := h.elim_nhds_subcover' (fun x hx => {y | y ∈ s → y ∈ v x hx})
    (fun x hx => eventually_nhdsWithin_iff.mp (hv x hx))
  refine ⟨a, ha.to_subtype, fun i => v i.val i.val.property, ?_, fun _ => hP _ _⟩
  intro x hx
  obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hm hx⟩

/-- Nullity of the image, by localizing in the source. -/
theorem null_image_local {E : Type} [TopologicalSpace E] {s : Set E}
    (h : IsLindelof s) {F : Type*} [MeasurableSpace F] {μ : Measure F} {f : E → F}
    (loc : ∀ x ∈ s, ∃ u ∈ 𝓝[s] x, μ (f '' u) = 0) : μ (f '' s) = 0 := by
  obtain ⟨ι, hι, u, hu, hn⟩ := countable_pieces_of_lindelof h loc
  apply measure_mono_null (image_mono hu)
  rw [image_iUnion]
  exact measure_iUnion_null hn

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  {d : ℝ} {k : ℕ∞}

theorem hausdorff_image_null {s t : Set E} (hst : s ⊆ t) {f : E → F}
    (hd : 0 ≤ d) (hs : μH[d] s = 0) (hk : 1 ≤ k) (hf : ∀ x ∈ s, CNearAt k f t x) :
    μH[d] (f '' s) = 0 := by
  refine null_image_local (isLindelof_iff_lindelofSpace.mpr inferInstance) ?_
  intro x hx
  obtain ⟨g, he, hg⟩ := hf x hx
  have hc : ContDiffAt ℝ 1 g x :=
    (hg.self_of_nhdsWithin (hst hx)).of_le (WithTop.coe_le_coe.mpr hk)
  obtain ⟨K, u, hu, hl⟩ := hc.exists_lipschitzOnWith
  let v := s ∩ u ∩ {y | g y = f y}
  refine ⟨v, inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hu))
    (nhdsWithin_mono x hst he), ?_⟩
  have he' : EqOn g f v := fun _ hy => hy.2
  have hv : μH[d] v = 0 := measure_mono_null (fun _ hy => hy.1.1) hs
  have ml : LipschitzOnWith K g v := hl.mono (fun _ hy => hy.1.2)
  have hm := ml.hausdorffMeasure_image_le hd
  rw [he'.image_eq, hv, mul_zero] at hm
  exact nonpos_iff_eq_zero.mp hm

namespace Atlas

variable {m n : ℕ} {M : Atlas m} {N : Atlas n} {s t : Set M}

theorem Null.mono (h : M.Null d t) (hs : s ⊆ t) : M.Null d s :=
  fun c hc => measure_mono_null (image_mono (inter_subset_inter_right _ hs)) (h c hc)

theorem Null.union (h : M.Null d s) (h' : M.Null d t) : M.Null d (s ∪ t) := by
  intro c hc
  rw [inter_union_distrib_left, image_union]
  exact measure_union_null (h c hc) (h' c hc)

theorem null_empty : M.Null d ∅ := by
  intro c hc
  rw [inter_empty, image_empty, measure_empty]

theorem null_iUnion {ι : Sort*} [Countable ι] {f : ι → Set M} (h : ∀ i, M.Null d (f i)) :
    M.Null d (⋃ i, f i) := by
  intro c hc
  rw [inter_iUnion, image_iUnion]
  exact measure_iUnion_null fun i => h i c hc

theorem null_biUnion {ι : Type*} {u : Set ι} {f : ι → Set M}
    (hu : u.Countable) (h : ∀ i ∈ u, M.Null d (f i)) :
    M.Null d (⋃ i ∈ u, f i) := by
  have := hu.to_subtype
  rw [biUnion_eq_iUnion]
  exact null_iUnion fun i => h _ i.2

theorem Good.null_local (hM : M.Good k)
    (loc : ∀ p ∈ s, ∃ v ∈ 𝓝[s] p, M.Null d v) : M.Null d s := by
  intro c hc
  have ch := hM.valid hc
  have hl : IsLindelof (c.dom ∩ s) := by
    have h : IsLindelof (c.coord '' (c.dom ∩ s)) := isLindelof_iff_lindelofSpace.mpr inferInstance
    rw [← (ch.left.mono inter_subset_left).image_image]
    exact h.image_of_continuousOn
      (ch.inv_cont.mono (image_subset_iff.mpr (fun _ hp => ch.maps hp.1)))
  refine null_image_local hl fun p hp => ?_
  obtain ⟨v, hv, hn⟩ := loc p hp.2
  exact ⟨c.dom ∩ v, inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (nhdsWithin_mono _ inter_subset_right hv), hn c hc⟩

theorem null_image_coord {f : E → M} {u v : Set E} (hu : u ⊆ v)
    (hd : 0 ≤ d) (hn : μH[d] u = 0) (hk : 1 ≤ k)
    (hf : ∀ x ∈ u, ∀ ⦃c⦄, c ∈ M.charts → f x ∈ c.dom →
      CNearAt k (c.coord ∘ f) v x) :
    M.Null d (f '' u) := by
  intro c hc
  let t := u ∩ f ⁻¹' c.dom
  have sub : t ⊆ v := fun _ hx => hu hx.1
  have ht : μH[d] t = 0 := measure_mono_null inter_subset_left hn
  have hf' : ∀ x ∈ t, CNearAt k (c.coord ∘ f) v x :=
    fun x hx => hf x hx.1 hc hx.2
  refine measure_mono_null ?_ (hausdorff_image_null sub hd ht hk hf')
  rintro _ ⟨_, ⟨hm, x, hx, rfl⟩, rfl⟩
  exact ⟨x, ⟨hx, hm⟩, rfl⟩

theorem Plot.null_image {f : E → M} {u v : Set E} (hf : M.Plot 1 f v) (hu : u ⊆ v)
    (hd : 0 ≤ d) (hn : μH[d] u = 0) :
    M.Null d (f '' u) :=
  null_image_coord hu hd hn le_rfl (fun x hx => hf.reg x (hu hx))

theorem null_image_local {P : Type} [TopologicalSpace P] {u : Set P}
    (hl : IsLindelof u) {f : P → M}
    (loc : ∀ x ∈ u, ∃ v ∈ 𝓝[u] x, M.Null d (f '' v)) :
    M.Null d (f '' u) := by
  obtain ⟨ι, hι, v, hv, hn⟩ := countable_pieces_of_lindelof hl loc
  refine Null.mono ?_ (image_mono hv)
  rw [image_iUnion]
  exact null_iUnion hn

theorem Map.null_image {f : M → N} (hf : M.Map N k f) {j : ℕ∞} (hM : M.Good j)
    (hk : 1 ≤ k) (hd : 0 ≤ d) (hs : s ⊆ M.pts) (hl : IsLindelof s) (hn : M.Null d s) :
    N.Null d (f '' s) := by
  apply null_image_local hl
  intro p hp
  obtain ⟨c, hc, hp'⟩ := hM.cover p (hs hp)
  have c' := hM.valid hc
  refine ⟨c.dom ∩ s,
    inter_mem (nhdsWithin_mono p hs (c'.isOpen.2 p hp')) self_mem_nhdsWithin, ?_⟩
  rw [← (c'.left.mono inter_subset_left).image_image, ← image_comp]
  refine null_image_coord (v := c.box)
    (image_subset_iff.mpr (fun _ h => c'.maps h.1)) hd (hn c hc) hk ?_
  rintro _ ⟨q, hq, rfl⟩ b hb hm
  rw [Function.comp_apply, c'.left hq.1] at hm
  exact hf.reg hc q hq.1 hb hm

theorem Good.coord_null (hM : M.Good k) {c : Chart m M} (hc : c ∈ M.charts)
    (hs : s ⊆ c.dom) (hd : 0 ≤ d) : M.Null d s ↔ μH[d] (c.coord '' s) = 0 := by
  constructor
  · intro h
    have hn := h c hc
    rwa [inter_eq_self_of_subset_right hs] at hn
  · intro hn
    have c' := hM.valid hc
    rw [← (c'.left.mono hs).image_image]
    refine null_image_coord (v := c.box) ?_ hd hn (le_max_left 1 k) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact c'.maps (hs hp)
    · rintro _ ⟨p, hp, rfl⟩ b hb hp'
      rw [c'.left (hs hp)] at hp'
      exact (hM.compat hc hb p (hs hp) hp').1

end Atlas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
