module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Separated.Escape
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A point law collapsing by drift -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith MeasureTheory Filter Topology
open scoped Ac ENNReal

variable {R : Arith} [CompactSpace (Point R)]
  {E : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  (μ : Measure E) [IsProbabilityMeasure μ]

private theorem integrable_coord (f : E → Point R)
    (hf : ∀ X, LowerSemicontinuous fun e => f e X) (X) :
    Integrable (fun e => f e X) μ := by
  obtain ⟨c,hc⟩ :=
    (isCompact_range (Point.continuous_apply X).norm).bddAbove
  exact (integrable_const c).mono' (hf X).measurable.aestronglyMeasurable
    (.of_forall fun _ => hc (Set.mem_range_self _))

private theorem pointwise [μ.IsOpenPosMeasure] (x : Point R) (f : E → Point R)
    (hf : ∀ X, LowerSemicontinuous fun e => f e X)
    (h : ∀ X, (∫ e, f e X ∂μ) ≤ x X) (e₀ : E) :
    f e₀ ≤ x := by
  intro X
  by_contra! hx
  obtain ⟨r, hr, he⟩ := exists_between hx
  have hr₀ := (x.nonneg X).trans_lt hr
  let A := {e | r < f e X}
  have hop : IsOpen A := (hf X).isOpen_preimage _
  have hp : 0 < μ.real A :=
    ENNReal.toReal_pos (hop.measure_pos μ ⟨_,he⟩).ne' (measure_ne_top _ _)
  have pow (n : ℕ) : ∃ Y, ∀ p : Point R, p Y = p X ^ n := by
    induction n with
    | zero => exact ⟨tUnit R.C, by simp⟩
    | succ n ih =>
      obtain ⟨Y, hY⟩ := ih
      exact ⟨Y ⊗ₒ X, fun p => by rw [Point.tensor, hY, pow_succ]⟩
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (x.nonneg _) hr₀.le) ((div_lt_one hr₀).mpr hr)
  apply hp.not_ge
  refine ge_of_tendsto tend (.of_forall fun n => ?_)
  obtain ⟨Y, hY⟩ := pow n
  rw [div_pow, le_div_iff₀ (pow_pos hr₀ n), ← hY]
  calc
    _ = ∫ e, A.indicator (fun _ => r^n) e ∂μ := by
      rw [integral_indicator hop.measurableSet, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ e, f e Y ∂μ := by
      refine integral_mono ((integrable_const _).indicator hop.measurableSet)
        (integrable_coord μ f hf _) fun e => ?_
      by_cases ha : e ∈ A
      · rw [Set.indicator_of_mem ha, hY]
        exact pow_le_pow_left₀ hr₀.le (le_of_lt ha) _
      · rw [Set.indicator_of_notMem ha]
        exact (f e).nonneg _
    _ ≤ _ := h _

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct
open ArithmeticIntersections FundamentalCurve MeasureTheory Filter Topology

variable {R : Arith} [R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] {D : R.wires.SubRightAct G}
    [CompactSpace D.Spec] [NoncompactSpace G] [(cocompact G).IsCountablyGenerated]
    {E : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

public theorem Separated.collapse (h : D.Separated)
    (f : E → D.Spec) (hf : ∀ X, LowerSemicontinuous fun e => f e X)
    (inv : ∀ z X, ∫ e, f e X ∂μ = ∫ e, D.actPoint z (f e) X ∂μ)
    (x : D.Spec) (hx : ∀ z, D.actPoint z x = x)
    (free : ∀ e, ¬(f e).IsGeneric → f e ≠ x → ∀ z, D.actPoint z (f e) = f e → z = 1)
    (e₀ : E) (hng : ¬(f e₀).IsGeneric) :
    f e₀ = x := by
  apply h.maximal ⟨_, hng⟩ x
  refine pointwise μ x f hf (fun X => ?_) e₀
  let F (z : G) (e : E) := D.actPoint z (f e) X
  have hi (z) : Integrable (F z) μ := by
    unfold F
    simp_rw [h.acts _ _ _]
    exact integrable_coord μ f hf _
  suffices Tendsto (fun z => ∫ e, max (F z e) (x X) ∂μ) (cocompact G)
      (𝓝 (∫ _ : E, x X ∂μ)) by
    simp at this
    refine ge_of_tendsto this (.of_forall fun z => ?_)
    rw [inv z]
    exact integral_mono (hi z) ((hi z).sup (integrable_const _)) fun _ => le_max_left _ _
  obtain ⟨c, hc⟩ :=
    (isCompact_range ((Point.continuous_apply X).max (continuous_const (y := x X))).norm).bddAbove
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => c)
    (.of_forall fun z => ((hi z).sup (integrable_const _)).aestronglyMeasurable)
    (.of_forall fun z => .of_forall fun e => hc (Set.mem_range_self _))
    (integrable_const _) (.of_forall fun e => ?_)
  unfold F
  by_cases he : f e = x
  · simp_rw [he, hx, max_self]; exact tendsto_const_nhds
  have t : Tendsto (fun z => D.actPoint z (f e)) (cocompact G) (𝓝 (Point.generic _)) := by
    by_cases hg : (f e).IsGeneric
    · simp_rw [show f e = Point.generic _ from Point.ext hg, D.actPoint_generic]
      exact tendsto_const_nhds
    refine h.escape ⟨_, hg⟩ fun z hz => free e hg he z ?_
    exact congrArg Pt.toPoint hz
  have t' := ((Point.continuous_apply X).continuousAt.tendsto.comp t).max
    (tendsto_const_nhds (x := x X))
  rw [max_eq_right (x.generic_le X)] at t'
  exact t'

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
