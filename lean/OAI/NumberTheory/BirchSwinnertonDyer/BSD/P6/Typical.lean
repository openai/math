module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.P6Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Disk
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

open Asymptotics BSD.Chart BSD.P3.Germ

/-- Exceptions contained in the heavy atoms of a controlled measure. -/
def Sparse (E : Set ℂ) : Prop :=
  ∃ μ, Blue μ 3 ∧ ∀ z ∈ E, 1 ≤ μ {z}

lemma Blue.sparse {μ : Measure ℂ} (h : Blue μ 3) {E : Set ℂ}
    (hE : ∀ z ∈ E, 1 ≤ μ {z}) : Sparse E := ⟨_,h,hE⟩

namespace Sparse

variable {E F : Set ℂ}

lemma empty : Sparse ∅ := Blue.zero.sparse (by simp)

lemma union (h : Sparse E) (h' : Sparse F) : Sparse (E ∪ F) := by
  obtain ⟨μ,hm,h⟩ := h
  obtain ⟨ν,hn,k⟩ := h'
  apply (hm.add hn).sparse
  intro z hz
  rw [Measure.add_apply]
  exact hz.elim (fun e => (h _ e).trans le_self_add) (fun f => (k _ f).trans le_add_self)

lemma mono (h : Sparse E) (hF : F ⊆ E) : Sparse F :=
  let ⟨_,hm,h⟩ := h
  hm.sparse fun z hz => h z (hF hz)

lemma count {μ : Measure ℂ} (h : ∀ z ∈ E, 1 ≤ μ {z}) {s : Set ℂ} (hs : μ s < ∞) :
    (s ∩ E).Finite ∧ ((s ∩ E).ncard : ℝ) ≤ μ.real s := by
  have bound (t : Finset ℂ) (ht : (t : Set ℂ) ⊆ s ∩ E) : (t.card : ℝ) ≤ μ.real s := by
    have ht' : (t.card : ℝ≥0∞) ≤ μ s := calc
      _ = ∑ _z ∈ t, (1:ℝ≥0∞) := by simp
      _ ≤ ∑ z ∈ t, μ {z} := Finset.sum_le_sum fun z hz => h z (ht hz).2
      _ = μ t := sum_measure_singleton
      _ ≤ _ := measure_mono (ht.trans inter_subset_left)
    simpa [Measure.real] using ENNReal.toReal_mono hs.ne ht'
  by_cases hf : (s ∩ E).Finite
  · refine ⟨hf,?_⟩
    rw [ncard_eq_toFinset_card _ hf]
    exact bound hf.toFinset (by simp)
  · obtain ⟨n, hn⟩ := exists_nat_gt (μ.real s)
    obtain ⟨t,ht,rfl⟩ := Set.Infinite.exists_subset_card_eq hf n
    exact (hn.not_ge (bound t ht)).elim

lemma bounded (h : Sparse E) (R : ℝ) : (closedBall 0 R ∩ E).Finite :=
  let ⟨_,hm,h⟩ := h
  have := hm.locallyFinite
  (count h measure_closedBall_lt_top).1

lemma chart (h : Sparse E) : (region (1/2) ∩ E).Finite :=
  let ⟨_,hm,h⟩ := h
  (count h hm.chart).1

lemma translated (h : Sparse E) :
    ∃ (σ : ℕ) (C : ℝ), 1 ≤ C ∧
      ∀ Y R : ℝ, C * (1 + Real.log (2+|Y|))^σ ≤ R →
        ((closedBall ((Y:ℂ)*Complex.I) R ∩ E).ncard : ℝ) ≤ C * R^3 := by
  obtain ⟨μ,hm,h⟩ := h
  obtain ⟨C,σ,hC⟩ := hm.budget.bounds
  have hc := hC.C_ge
  have := hm.locallyFinite
  refine ⟨σ,C,hc,fun Y R hR => (count h measure_closedBall_lt_top).2.trans ?_⟩
  have hy : 0 ≤ 1 + Real.log (2+|Y|) :=
    (show 0 ≤ 1 + Bound.ell Y by positivity).trans (Blue.logSize_ge Y)
  have hr : 0 ≤ R := le_trans (by positivity) hR
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hC.disk _ _ hR)

lemma cubic (h : Sparse E) :
    (fun R => ((closedBall 0 R ∩ E).ncard : ℝ)) =O[atTop] fun R => R^3 := by
  obtain ⟨σ,C,_,h⟩ := h.translated
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (C * (1 + Real.log (2+|0|))^σ),eventually_ge_atTop 0]
    with R hR hr
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  simpa using h 0 R hR

lemma discrete (h : Sparse E) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ∉ E := by
  have hR := closedBall_mem_nhds_of_mem
    (lt_add_one (dist z 0))
  have hE := nhdsNE_le_cofinite z
    (mem_cofinite.mpr (show (closedBall 0 (dist z 0 + 1) ∩ E)ᶜᶜ |>.Finite by
      rw [compl_compl]; exact h.bounded _))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hR, hE] with w hw hwe
  exact fun hw' ↦ hwe ⟨hw, hw'⟩

end Sparse

/-- Filter of positive-radius disks passing a single detector budget.
The measure may vary with the property being tested; combine finitely
many properties by adding the measures. -/
def typical : Filter Disk where
  sets := {s | ∃ μ, Blue μ 3 ∧ ∀ D : Disk, 0 < D.r → μ D.set < 1 → D ∈ s}
  univ_sets := ⟨_,.zero,fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨_,hm,h⟩ he => ⟨_,hm,fun D hd hd' => he (h D hd hd')⟩
  inter_sets := by
    rintro _ _ ⟨μ,hm,h⟩ ⟨ν,hn,k⟩
    refine ⟨_,hm.add hn,fun D hd hd' => ?_⟩
    rw [Measure.add_apply] at hd'
    exact ⟨h _ hd (le_self_add.trans_lt hd'), k _ hd (le_add_self.trans_lt hd')⟩

lemma typical_pos : ∀ᶠ D in typical, 0 < D.r := ⟨_,.zero,fun _ h _ => h⟩

lemma eventually_typical {P : Disk → Prop} :
    (∀ᶠ D in typical, P D) ↔
      ∃ μ, Blue μ 3 ∧ ∀ D : Disk, 0 < D.r → μ D.set < 1 → P D :=
  Iff.rfl

lemma Blue.small_nhds {d} {μ : Measure ℂ} (h : Blue μ d) {z} (hz : μ {z} < 1) :
    ∃ U ∈ 𝓝 z, μ U < 1 := by
  have := h.locallyFinite
  obtain ⟨_,hU,o,h⟩ := Set.exists_isOpen_lt_of_lt _ _ hz
  exact ⟨_,o.mem_nhds (hU (mem_singleton z)),h⟩

lemma sparse_typical {P : Disk → Prop} (h : ∀ᶠ D in typical, P D) :
    ∃ E, Sparse E ∧ ∀ z ∉ E, ∃ U ∈ 𝓝 z, ∀ D : Disk, 0 < D.r → D.set ⊆ U → P D := by
  obtain ⟨μ,hm,h⟩ := eventually_typical.mp h
  refine ⟨{z | 1 ≤ μ {z}},hm.sparse (fun _ hz => hz),fun z hz => ?_⟩
  obtain ⟨_,hU,h'⟩ := hm.small_nhds (not_le.mp hz)
  exact ⟨_,hU,fun D hd hd' => h D hd ((measure_mono hd').trans_lt h')⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
