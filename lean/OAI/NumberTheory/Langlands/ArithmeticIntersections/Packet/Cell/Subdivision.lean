module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack
import OAI.NumberTheory.Langlands.TimeGrid

/-! Exact (a.e.) finite subdivision of open cells. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace Cell

/-- Disjoint subdivision covering a.e. -/
structure Subdivision (c : Cell G) where
  ι : Type
  [fintype : Fintype ι]
  part : ι → Cell G
  disjoint : Pairwise fun i j ↦ Disjoint (part i).set (part j).set
  subset : ∀ i, (part i).set ⊆ c.set
  ae_cover : ∀ᵐ x ∂kappa G, x ∈ c.set → ∃ i, x ∈ (part i).set

attribute [instance] Subdivision.fintype

namespace Subdivision

variable {c : Cell G} (D : Subdivision c)

/-- Pack on a subdivision. -/
abbrev pack (age : D.ι → ℝ) (h : ∀ i, 0 < age i) : StripPack G where
  ι := D.ι
  strip i := ⟨D.part i, age i, h i⟩
  disjoint := D.disjoint

theorem pack_ae {a : ℝ} (ha : 0 < a) :
    (D.pack (fun _ ↦ a) (fun _ ↦ ha)).profile.toFun =ᵐ[kappa G] (c.strip a).toFun := by
  filter_upwards [D.ae_cover] with x hx
  rw [strip_apply, max_eq_left ha.le]
  by_cases h : x ∈ c.set
  · obtain ⟨i, hi⟩ := hx h
    rw [indicator_of_mem h, StripPack.profile_apply_of_mem _ (i := i) hi]
  · rw [indicator_of_notMem h]
    exact StripPack.profile_apply_of_notMem _ (fun i hi ↦ h (D.subset i hi))

theorem closure_eq : closure c.set = ⋃ i, closure (D.part i).set := by
  rw [← closure_iUnion_of_finite]
  apply subset_antisymm _ (closure_mono (iUnion_subset D.subset))
  apply closure_minimal _ isClosed_closure
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨y, ⟨hy, hy'⟩, h⟩ := (Measure.dense_of_ae D.ae_cover).inter_open_nonempty
    (U ∩ c.set) (hU.inter c.isOpen) ⟨x, hxU, hx⟩
  exact ⟨y, hy, mem_iUnion.mpr (h hy')⟩

end Subdivision

private theorem uniform (c : Cell G) {P : Cell G → Prop}
    (h : ∀ x ∈ closure c.set, ∃ V ∈ 𝓝 x, ∀ d : Cell G, closure d.set ⊆ V → P d) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∀ x ∈ closure c.set, ∀ d : Cell G,
      (∀ y ∈ closure d.set, y / x ∈ U) → P d := by
  let Q (K : Set (TimeGroup G)) := ∃ U ∈ 𝓝 (1 : TimeGroup G), ∀ x ∈ K, ∀ d : Cell G,
    (∀ y ∈ closure d.set, y / x ∈ U) → P d
  apply c.isCompact.induction_on (p := Q)
  · exact ⟨univ, univ_mem, fun _ hx ↦ hx.elim⟩
  · rintro _ _ hst ⟨U, hU, h⟩
    exact ⟨U, hU, fun x hx ↦ h x (hst hx)⟩
  · rintro _ _ ⟨U, hU, h⟩ ⟨V, hV, h'⟩
    refine ⟨_, inter_mem hU hV, ?_⟩
    rintro x (hx|hx) d hd
    · exact h x hx d fun _ hy ↦ (hd _ hy).1
    · exact h' x hx d fun _ hy ↦ (hd _ hy).2
  · intro x hx
    obtain ⟨V, hV, h⟩ := h x hx
    have hv : (fun p : TimeGroup G × TimeGroup G ↦ p.1 * p.2) ⁻¹' V ∈ 𝓝 (1, x) :=
      continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨U, hU, t, ht, hUt⟩ := mem_nhds_prod_iff.mp hv
    refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, U, hU, fun z hz d hd ↦ h d (fun y hy ↦ ?_)⟩
    have : y / z * z ∈ V := hUt (a := (y / z, z)) ⟨hd y hy, hz⟩
    simpa using this

private theorem from_partition (c : Cell G) {P : Cell G → Prop} {s : Set (TimeGroup G)}
    (D : JPartition (kappa G) s) (hs : c.set = interior s)
    (hr : ∀ i, IsOpenRect (interior (D.cell i)))
    (hp : ∀ i (hne : (interior (D.cell i)).Nonempty), P ⟨_, hr i, hne⟩) :
    ∃ D : c.Subdivision, ∀ i, P (D.part i) := by
  classical
  refine ⟨{
    ι := {i // (interior (D.cell i)).Nonempty}
    part i := ⟨_, hr i, i.2⟩
    disjoint := fun _ _ h ↦ (D.disjoint_cell (fun e ↦ h (Subtype.ext e))).mono
      interior_subset interior_subset
    subset i := hs.symm ▸ interior_mono (D.cell_subset i)
    ae_cover := ?_ }, fun i ↦ hp i i.2⟩
  filter_upwards [ae_all_iff.mpr (fun i ↦ (D.jordanSet_cell i).interior_ae_eq)] with x hx hx'
  rw [hs] at hx'
  have hm := interior_subset hx'
  rw [← D.iUnion_cell] at hm
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  have hi' := (hx i).mpr hi
  exact ⟨⟨i, x, hi'⟩, hi'⟩

open Multiplicative

theorem exists_subdivision_local [T2Space G] (c : Cell G) {P : Cell G → Prop}
    (h : ∀ x ∈ closure c.set, ∃ V ∈ 𝓝 x, ∀ d : Cell G, closure d.set ⊆ V → P d) :
    ∃ D : c.Subdivision, ∀ i, P (D.part i) := by
  obtain ⟨U, hU, h⟩ := uniform c h
  obtain ⟨W, hW, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hU
  change (W : Set ℝ) ∈ 𝓝 (0 : ℝ) at hW
  obtain ⟨δ, hδ, hW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨a, b, s, hs, hj, he⟩ := c.rect
  have hab : a < b := by
    obtain ⟨x, hx⟩ := c.nonempty
    rw [he] at hx
    exact hx.1.1.trans hx.1.2
  obtain ⟨D0, hD⟩ := JPartition.exists_Ioc hab.le (half_pos hδ)
  let D : JPartition volume (toAdd ⁻¹' Ioc a b) := D0
  have hI (a b : ℝ) : interior (toAdd ⁻¹' Ioc a b) = toAdd ⁻¹' Ioo a b :=
    show interior (Ioc a b) = Ioo a b from interior_Ioc
  have hr (i : D.ι) : ∃ l r, interior (D.cell i) = toAdd ⁻¹' Ioo l r := by
    obtain ⟨l, r, he, _⟩ := hD i
    exact ⟨l, r, (congrArg interior (show D.cell i = toAdd ⁻¹' Ioc l r from he)).trans (hI l r)⟩
  have hm (i : D.ι) : ∀ x ∈ closure (D.cell i), ∀ y ∈ closure (D.cell i), y / x ∈ W := by
    change ∀ x ∈ closure (D0.cell i), ∀ y ∈ closure (D0.cell i), y - x ∈ (W : Set ℝ)
    obtain ⟨l, r, he, hl⟩ := hD i
    rw [he]
    intro x hx y hy
    apply hW
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hx := closure_minimal Ioc_subset_Icc_self isClosed_Icc hx
    have hy := closure_minimal Ioc_subset_Icc_self isClosed_Icc hy
    constructor
    · linarith [hx.2, hy.1]
    · linarith [hx.1, hy.2]
  obtain ⟨E, hE⟩ := JPartition.exists_mesh hj (fun s ↦ ∀ x ∈ s, ∀ y ∈ s, y / x ∈ V) (by
    intro x _
    have hV : (fun p : G × G ↦ p.1 / p.2) ⁻¹' V ∈ 𝓝 (x, x) :=
      (continuous_fst.div' continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨u, hu, v, hv, h⟩ := mem_nhds_prod_iff.mp hV
    exact ⟨_, inter_mem hu hv, fun _ ht y hy z hz ↦ h (a := (z, y)) ⟨(ht hz).1, (ht hy).2⟩⟩)
  have hs' : c.set = interior ((toAdd ⁻¹' Ioc a b) ×ˢ s) := by
    rw [interior_prod_eq, hI, hs.interior_eq, he]
  have hr' (i : (D.prod E).ι) : IsOpenRect (interior ((D.prod E).cell i)) := by
    obtain ⟨l, r, he⟩ := hr i.1
    exact ⟨l, r, interior (E.cell i.2), isOpen_interior, (E.jordanSet_cell _).interior, by
      rw [interior_prod_eq, he]⟩
  apply from_partition c (D.prod E) hs' hr'
  intro i hne
  obtain ⟨x, hx⟩ := hne
  apply h x
  · rw [hs']
    exact subset_closure (interior_mono ((D.prod E).cell_subset i) hx)
  · intro y hy
    have hx' := subset_closure (interior_subset hx)
    have hy' := closure_mono interior_subset hy
    rw [closure_prod_eq] at hx' hy'
    exact hUV ⟨hm _ _ hx'.1 _ hy'.1, hE _ _ hx'.2 _ hy'.2⟩

theorem exists_subdivision [T2Space G] (c : Cell G) {P : Cell G → Prop} (h : Fine P) :
    ∃ D : c.Subdivision, ∀ i, P (D.part i) :=
  c.exists_subdivision_local fun x _ ↦ h x

end Cell

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
