module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirCore

/-! # Ball density at a point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real


namespace HasDensityAt

variable {μ ν : Measure ℂ} {z : ℂ} {a b : ℝ}

lemma unique (ha : HasDensityAt μ z a) (hb : HasDensityAt μ z b) : a = b :=
  (ENNReal.ofReal_eq_ofReal_iff ha.nonneg hb.nonneg).mp (tendsto_nhds_unique ha.tendsto hb.tendsto)

lemma congr {s : Set ℂ} (ha : HasDensityAt μ z a) (hs : s ∈ 𝓝 z)
    (h : ∀ t, MeasurableSet t → t ⊆ s → μ t = ν t) : HasDensityAt ν z a := by
  refine ⟨ha.nonneg,ha.tendsto.congr' ?_⟩
  obtain ⟨r,hr,hrs⟩ := nhds_basis_closedBall.mem_iff.mp hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)] with t ht
  rw [h _ measurableSet_closedBall ((closedBall_subset_closedBall ht).trans hrs)]

lemma add (ha : HasDensityAt μ z a) (hb : HasDensityAt ν z b) :
    HasDensityAt (μ+ν) z (a+b) := by
  refine ⟨add_nonneg ha.nonneg hb.nonneg,?_⟩
  simp_rw [Measure.add_apply, ENNReal.add_div, ENNReal.ofReal_add ha.nonneg hb.nonneg]
  exact ha.tendsto.add hb.tendsto

lemma volume_one (z : ℂ) : HasDensityAt volume z 1 := by
  refine ⟨by norm_num, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [ENNReal.div_self (measure_closedBall_pos _ _ hr).ne' (isCompact_closedBall ..).measure_ne_top,
    ENNReal.ofReal_one]

lemma smul (ha : HasDensityAt μ z a) (k : ℝ≥0) :
    HasDensityAt ((k:ℝ≥0∞) • μ) z (k*a) := by
  refine ⟨mul_nonneg k.coe_nonneg ha.nonneg,?_⟩
  simp_rw [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul k.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine (ENNReal.Tendsto.const_mul ha.tendsto (.inr (by simp))).congr (fun t ↦ ?_)
  simp only [div_eq_mul_inv,mul_assoc]

end HasDensityAt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
