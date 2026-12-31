module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Call functions control linear growth away from the origin -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def hinge (v : E) (c : ℝ) (z : E) : ℝ := max (⟪v, z⟫ - c) 0

theorem hinge_nonneg (v : E) (c) (z) : 0 ≤ hinge v c z := le_max_right _ _

@[fun_prop] theorem continuous_hinge (v : E) (c) : Continuous (hinge v c) := by
  unfold hinge; fun_prop

theorem hinge_smul (v : E) (c) {r : ℝ} (hr : 0 ≤ r) :
    hinge (r • v) (r*c) = r • hinge v c := by
  ext z
  simp only [hinge, Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
  rw [mul_max_of_nonneg _ _ hr, mul_zero, mul_sub]

variable [FiniteDimensional ℝ E]

/-- A fixed sum of calls at strike c. Controls norm where ‖z‖ ≥ size * c. -/
def hedge (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) : E → ℝ :=
  let e := stdOrthonormalBasis ℝ E
  ∑ i, (2:ℝ) • (hinge (e i) c + hinge (-e i) c)

def hedgeSize (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  2 * Module.finrank ℝ E + 1

omit [FiniteDimensional ℝ E] in
theorem hedgeSize_pos : 0 < hedgeSize E := by unfold hedgeSize; positivity

theorem hedge_nonneg (c) (z : E) : 0 ≤ hedge E c z := by
  simp only [hedge, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num)
    (add_nonneg (hinge_nonneg ..) (hinge_nonneg ..))

theorem hedge_bound {c : ℝ} (hc : 0 ≤ c) (z : E) (hz : hedgeSize E * c ≤ ‖z‖) :
    ‖z‖ ≤ hedge E c z := by
  let e := stdOrthonormalBasis ℝ E
  have h : ‖z‖ ≤ ∑ i, (c + (hinge (e i) c z + hinge (-e i) c z)) := by
    conv_lhs => rw [← e.sum_repr' z]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, hinge, hinge, inner_neg_left]
    rw [abs_le]
    constructor
    · linarith [le_max_right (⟪e i, z⟫ - c) 0, le_max_left (-⟪e i, z⟫ - c) 0]
    · linarith [le_max_left (⟪e i, z⟫ - c) 0, le_max_right (-⟪e i, z⟫ - c) 0]
  simp only [hedge, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold hedgeSize at hz
  linarith

variable [MeasurableSpace E]

def Calls (μ : Measure E) : Prop :=
  ∀ v : E, ∀ {c : ℝ}, 0 < c → Integrable (hinge v c) μ

structure Hits (μ : Measure E) (P : E → ℝ → ℝ) : Prop where
  calls : Calls μ
  integral : ∀ v : E, ∀ {c : ℝ}, 0 < c → ∫ z, hinge v c z ∂μ = P v c

variable {μ : Measure E}

theorem Calls.integrable_hedge (h : Calls μ) {c : ℝ} (hc : 0 < c) : Integrable (hedge E c) μ :=
  integrable_finsetSum' _ fun _ _ => ((h _ hc).add (h _ hc)).const_mul _

variable [BorelSpace E]

/-- Linear growth away from the origin is integrable whenever all calls are. -/
theorem Calls.integrable_linear (h : Calls μ) {s : Set E} (hs : 0 ∉ closure s) :
    IntegrableOn (fun z => 1 + ‖z‖) s μ := by
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp (isClosed_closure (s := s)).isOpen_compl 0 hs
  have hz (z : E) (h : z ∈ closure s) : r ≤ ‖z‖ := by
    by_contra! hr
    exact hr' (by simpa using hr : z ∈ Metric.ball 0 r) h
  apply IntegrableOn.mono_set _ subset_closure
  have hs' : 0 < hedgeSize E := hedgeSize_pos
  let c := r / hedgeSize E
  have hc : 0 < c := by unfold c; positivity
  refine ((h.integrable_hedge hc).restrict.const_mul (r⁻¹+1)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with z hzs
  rw [Real.norm_of_nonneg (by positivity)]
  have hzb := hedge_bound hc.le z (by
    simpa [c, mul_div_cancel₀ _ hs'.ne'] using hz z hzs)
  rw [add_mul, one_mul]
  refine add_le_add ?_ hzb
  rw [← div_eq_inv_mul, le_div_iff₀ hr, one_mul]
  exact (hz z hzs).trans hzb

theorem Calls.integrable (h : Calls μ) {f : E → ℝ} (hm : Measurable f) (hz : f =ᶠ[𝓝 0] 0)
    {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖)) : Integrable f μ := by
  let s := Function.support f
  have hs : 0 ∉ closure s := by
    rw [← mem_compl_iff, ← interior_compl, mem_interior_iff_mem_nhds]
    exact hz.mono fun _ hh hu => hu hh
  have hi : IntegrableOn f s μ :=
    ((h.integrable_linear hs).const_mul C).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  exact hi.integrable_of_forall_notMem_eq_zero (fun _ hh => not_not.mp hh)

end OAI.NumberTheory.Langlands.Bose
