module

public import OAI.NumberTheory.Langlands.JPartition.Partition
public import OAI.NumberTheory.Langlands.JGrid.Grid
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Trimming partitions and taking a diagonal sequence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

theorem JPartition.trim [T2Space X] [OpensMeasurableSpace X] [μ.Regular]
    {s : Set X} (D : JPartition μ s) (P : D.ι → Set X → Prop)
    (hP : ∀ i K, IsCompact K → K ⊆ interior (D.cell i) →
      ∃ u, IsOpen u ∧ JordanSet μ u ∧ K ⊆ u ∧ closure u ⊆ interior (D.cell i) ∧ P i u)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ E : JGrid μ, μ (s \ ⋃ i, E.core i) < ε ∧
      ∀ j, ∃ i, E.cell j = interior (D.cell i) ∧ P i (E.core j) := by
  classical
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable hε D.ι
  choose K hK hc hμ using fun i ↦ (D.jordanSet_cell i).interior.measurableSet.exists_isCompact_sdiff_lt
    (D.jordanSet_cell i).interior.measure_lt_top.ne (ENNReal.coe_pos.mpr (hδ i)).ne'
  choose u ho hj hK hu hp using fun i ↦ hP i (K i) (hc i) (hK i)
  let E : JGrid μ := {
    ι := {i // (u i).Nonempty}
    cell i := interior (D.cell i)
    core i := u i
    nonempty_core i := i.2
    jordanSet_cell i := (D.jordanSet_cell i).interior
    jordanSet_core i := hj i
    isOpen_cell _ := isOpen_interior
    isOpen_core i := ho i
    closure_core_subset i := hu i
    disjoint_cell := fun _ _ h ↦ (D.disjoint_cell (fun e ↦ h (Subtype.ext e))).mono
      interior_subset interior_subset }
  refine ⟨E, ?_, fun j ↦ ⟨j.1, rfl, hp _⟩⟩

  calc
    μ (s \ ⋃ j, E.core j) ≤ μ (⋃ i, D.cell i \ K i) := by
      apply measure_mono
      rintro x ⟨hx, hn⟩
      rw [← D.iUnion_cell] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨i, hi, fun h ↦ hn (mem_iUnion.mpr ?_)⟩
      exact ⟨⟨i, x, hK i h⟩, hK i h⟩
    _ ≤ ∑' i, μ (D.cell i \ K i) := measure_iUnion_le _
    _ ≤ ∑' i, (δ i : ℝ≥0∞) := by
      refine ENNReal.tsum_le_tsum fun i ↦ le_trans ?_ (hμ i).le
      apply le_of_eq
      apply measure_congr
      filter_upwards [(D.jordanSet_cell i).interior_ae_eq] with x hx
      change (_ ∧ _) = (_ ∧ _)
      rw [show (x ∈ interior (D.cell i)) = (x ∈ D.cell i) from hx]
    _ < ε := hδε

namespace JGrid

open Probability.Langlands

variable [Group X] [Group Y]

/-- Uniform right-smallness of cells. -/
def RightSmall (D : ℕ → JGrid μ) : Prop :=
  ∀ U ∈ 𝓝 (1 : X), ∀ᶠ n in atTop, ∀ i, ∀ x ∈ closure ((D n).cell i),
    ∀ y ∈ closure ((D n).cell i), x / y ∈ U

theorem RightSmall.prod [SFinite ν] {D : ℕ → JGrid μ} {E : ℕ → JGrid ν}
    (hD : RightSmall D) (hE : RightSmall E) : RightSmall (fun n ↦ (D n).prod (E n)) := by
  intro U hU
  obtain ⟨s, hs, t, ht, h⟩ := mem_nhds_prod_iff.mp hU
  filter_upwards [hD s hs, hE t ht] with n hn hn' i
  rw [closure_prod_eq]
  exact fun x hx y hy ↦ h ⟨hn _ _ hx.1 _ hy.1, hn' _ _ hx.2 _ hy.2⟩

variable [IsTopologicalGroup X] [FirstCountableTopology X]

theorem exists_fine_rightSmall_of_trim (s : ℕ → Set X) (hs : ∀ x, ∀ᶠ n in atTop, x ∈ s n)
    (P : JGrid μ → Prop)
    (h : ∀ n, ∀ U ∈ 𝓝 (1 : X), ∀ ε : ℝ≥0∞, ε ≠ 0 →
      ∃ D : JGrid μ, μ (s n \ ⋃ i, D.core i) < ε ∧ P D ∧ ∀ i, ∀ x ∈ closure (D.cell i),
        ∀ y ∈ closure (D.cell i), x / y ∈ U) :
    ∃ D : ℕ → JGrid μ, Fine D ∧ RightSmall D ∧ ∀ n, P (D n) := by
  obtain ⟨U, hU⟩ := (𝓝 (1 : X)).exists_antitone_basis
  obtain ⟨ε, hε, hε'⟩ := ENNReal.exists_pos_sum_of_countable (ε := ∞) (by simp) ℕ
  choose D hD hP h using fun n ↦ h n (U n) (hU.mem_iff.mpr ⟨n, subset_rfl⟩)
    (ε n) (ENNReal.coe_pos.mpr (hε n)).ne'
  have hr : RightSmall D := by
    intro V hV
    filter_upwards [hU.eventually_subset hV] with n hn
    exact fun i x hx y hy ↦ hn (h n i x hx y hy)
  refine ⟨D, ⟨?_, ?_⟩, hr, hP⟩
  · intro x W hW
    have hcont : (fun p : X × X ↦ p.1 * p.2) ⁻¹' W ∈ 𝓝 (1, x) :=
      continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hW)
    obtain ⟨V, hV, t, ht, h⟩ := mem_nhds_prod_iff.mp hcont
    refine ⟨t, ht, ?_⟩
    filter_upwards [hr V hV] with n hn i
    rintro ⟨y, hy, ht⟩ z hz
    have : z / y * y ∈ W := h (a := (z / y, y)) ⟨hn i z hz y hy, ht⟩
    simpa using this
  · have hsum : (∑' n, μ (s n \ ⋃ i, (D n).core i)) < ∞ :=
      lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n ↦ (hD n).le) hε'
    filter_upwards [ae_eventually_notMem hsum.ne] with x hx
    filter_upwards [hx, hs x] with n hn h
    exact mem_iUnion.mp (by_contradiction fun he ↦ hn ⟨h, he⟩)

theorem exists_fine_rightSmall_compact [CompactSpace X] [T2Space X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.Regular] :
    ∃ D : ℕ → JGrid μ, Fine D ∧ RightSmall D := by
  suffices ∃ D : ℕ → JGrid μ, Fine D ∧ RightSmall D ∧ ∀ _ : ℕ, True by simpa
  refine exists_fine_rightSmall_of_trim (fun _ ↦ univ)
    (fun _ ↦ Eventually.of_forall (fun _ ↦ trivial)) (fun _ ↦ True) ?_
  intro n U hU ε hε
  let P (s : Set X) := ∀ x ∈ s, ∀ y ∈ s, x / y ∈ U
  have hP (x : X) : ∃ t ∈ 𝓝 x, ∀ u ⊆ t, P u := by
    have hcont : (fun p : X × X ↦ p.1 / p.2) ⁻¹' U ∈ 𝓝 (x, x) :=
      (continuous_fst.div' continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨s, hs, t, ht, h⟩ := mem_nhds_prod_iff.mp hcont
    exact ⟨s ∩ t, inter_mem hs ht, fun _ hu x hx y hy ↦
      h (a := (x, y)) ⟨(hu hx).1, (hu hy).2⟩⟩
  obtain ⟨D, hD⟩ := JPartition.exists_mesh (μ := μ) .univ P (fun x _ ↦ hP x)
  obtain ⟨E, hE, h⟩ := D.trim (fun _ _ ↦ True) (fun i K hK hi ↦ by
    obtain ⟨s, hs, hj, hK, h⟩ := exists_isOpen_jordanSet μ hK isOpen_interior hi
    exact ⟨s, hs, hj, hK, h, trivial⟩) hε
  refine ⟨E, hE, trivial, fun j ↦ ?_⟩
  obtain ⟨i, hi, _⟩ := h j
  rw [hi]
  exact fun x hx y hy ↦ hD i x (closure_mono interior_subset hx) y (closure_mono interior_subset hy)

end JGrid

end OAI.NumberTheory.Langlands
