module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import OAI.NumberTheory.BSD.Prob.Degree.Splits
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Prod
import OAI.NumberTheory.BSD.Prob.Degree.SplitsDensity
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.BSD.Prob.Label.Basic
import Mathlib.MeasureTheory.Measure.Support
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section

open MeasureTheory TopologicalSpace Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Averages converge on events shrinking tightly around a value. -/
lemma tendsto_average_local [IsFiniteMeasure μ] {s : ℝ → Set X} {Z : Type*}
    [PseudoMetricSpace Z] (g : X → Z) {z : Z} {f : Z → ℝ}
    (hi : Integrable (fun x => f (g x)) μ) (hc : ContinuousAt f z)
    (hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (s r) ≠ 0)
    (hg : ∀ r, MapsTo g (s r) (Metric.ball z r)) :
    Tendsto (fun r => ⨍ x in s r, f (g x) ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (f z)) := by
  have ev {t} (ht : t ∈ 𝓝 (f z)) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ s r, f (g x) ∈ t := by
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hc ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr
    exact fun x hx => hb <| Metric.ball_subset_ball hr.le (hg r hx)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hs, ev (lt_mem_nhds ha)] with r hr h
    obtain ⟨x, hx, hle⟩ := exists_le_setAverage hr (measure_ne_top _ _) hi.integrableOn
    exact lt_of_lt_of_le (h x hx) hle
  · intro a ha
    filter_upwards [hs, ev (gt_mem_nhds ha)] with r hr h
    obtain ⟨x, hx, hle⟩ := exists_setAverage_le hr (measure_ne_top _ _) hi.integrableOn
    exact hle.trans_lt (h x hx)

namespace Degree

open HeckeWeil.AR

variable {L : Type*} [RankLat L]

/-- The normalized call differs from the payout at mean degree
by at most the normalized call at that mean (the residual). -/
lemma abs_callOn_div_sub_le (D : Degree L) {y : L} (hy : D.reg y)
    (h : 0 < len y) (t : ℝ) :
    |D.callOn y t / len y - max (D.d y / len y - t) 0| ≤
      D.callOn y (D.d y / len y) / len y := by
  rw [abs_of_nonneg]
  · rcases le_total (D.d y / len y) t with le | le
    · cash only [D.antitone_callOn y le, h]
    have e := D.monotone_putOn y le
    rw [putOn_eq, putOn_eq] at e
    cash only [e, h]
  cash only [D.le_callOn hy le_rfl t, D.callOn_nonneg y t, h]

variable {D : Degree L} {x : Label L X}

/-- An estimate of all normalized event residuals by the average of a pair cost. -/
def ResidualBound (D : Degree L) (x : Label L X) (cost : X × X → ℝ) : Prop :=
  ∀ s, MeasurableSet s → 0 < x.mass.real s →
    D.callOn (x.ev s) (D.d (x.ev s) / x.mass.real s) / x.mass.real s ≤
      ⨍ p in s ×ˢ s, cost p ∂(x.mass.prod x.mass)

/-- Resolve slope law given residual bounds for continuous pair costs
that can be made small on the diagonal. -/
lemma resolved_of_residual [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] (hD : D.RegularUSC) (hx : x.All D.Splits)
    {g : X → ℝ} (hg : Continuous g) (hi : Integrable g x.mass)
    (hd : ∀ s, MeasurableSet s → D.d (x.ev s) = ∫ a in s, g a ∂x.mass)
    (small : ∀ a ε, 0 < ε → ∃ cost : X × X → ℝ,
      Continuous cost ∧ Integrable cost (x.mass.prod x.mass) ∧
      cost (a,a) ≤ ε ∧ D.ResidualBound x cost) :
    D.Resolved x g := by
  refine ⟨hi, reg_ev hx, fun hs => hd _ hs, fun t => ?_⟩
  obtain ⟨c, hcm, hci, hc⟩ := hD.exists_callDensity hx t
  have call : D.call t = ∫ a, c a ∂x.mass := by simpa using hc _ MeasurableSet.univ
  rw [call]
  apply integral_congr_ae
  let z (a) := (a, c a)
  have hz : Measurable z := measurable_id.prodMk hcm

  -- Localize at a point in joint support.
  have hae : ∀ᵐ a ∂x.mass, z a ∈ (x.mass.map z).support :=
    ae_of_ae_map hz.aemeasurable Measure.support_mem_ae
  filter_upwards [hae] with a ha
  have target : |c a - max (g a - t) 0| ≤ 0 := by
    let s r := z ⁻¹' Metric.ball (z a) r
    have sm r : MeasurableSet (s r) := hz measurableSet_ball
    have hs : ∀ᶠ r in 𝓝[>] 0, x.mass (s r) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      unfold s
      rw [← Measure.map_apply hz measurableSet_ball]
      exact ((Measure.mem_support_iff_forall _).mp ha _ (Metric.ball_mem_nhds _ hr)).ne'
    have shrink {r} {b} (hb : b ∈ s r) : dist b a < r ∧ dist (c b) (c a) < r := by
      change z b ∈ Metric.ball _ _ at hb
      rwa [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hb
    have tc := tendsto_average_local c (f := id) hci continuousAt_id hs
      (fun _ _ hb => (shrink hb).2)
    have tg := tendsto_average_local id (f := g) hi hg.continuousAt hs
      (fun _ _ hb => (shrink hb).1)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    obtain ⟨cost, hcost, hcost_i, hdiag, hbound⟩ := small a ε hε
    have hs₂ : ∀ᶠ r in 𝓝[>] 0, x.mass.prod x.mass (s r ×ˢ s r) ≠ 0 := by
      filter_upwards [hs] with r hr
      rw [Measure.prod_prod]
      exact mul_ne_zero hr hr
    have tk := tendsto_average_local id (z := (a,a)) (f := cost)
      hcost_i hcost.continuousAt hs₂ fun _ _ hb => by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨(shrink hb.1).1, (shrink hb.2).1⟩
    refine le_trans ?_ hdiag
    apply le_of_tendsto_of_tendsto
      (tc.sub ((tg.sub_const t).max tendsto_const_nhds)).abs tk
    filter_upwards [hs] with r hr
    have hpos := ENNReal.toReal_pos hr (measure_ne_top _ _)
    refine le_trans ?_ (hbound _ (sm r) hpos)
    have h := D.abs_callOn_div_sub_le (reg_ev hx (s r)) (by rw [Label.len_ev]; exact hpos) t
    rw [Label.len_ev] at h
    simpa only [id_eq, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul,
      ← hc _ (sm r), ← hd _ (sm r)] using h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp target)

end Degree

/-- If conditional means agree and calls are smaller than those of
the coarse score, there is no conditional dispersion. -/
lemma ae_eq_of_call_le [IsFiniteMeasure μ] {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hm : Measurable g)
    (hmean : ∀ t, (∫ x in {x | t < g x}, f x ∂μ) =
      ∫ x in {x | t < g x}, g x ∂μ)
    {S : Set ℝ} (hS : Dense S)
    (hcall : ∀ t ∈ S, (∫ x, max (f x - t) 0 ∂μ) ≤ ∫ x, max (g x - t) 0 ∂μ) :
    f =ᵐ[μ] g := by
  obtain ⟨T, hTS, hTc, hTd⟩ := hS.exists_countable_dense_subset
  let A t := {x | t < g x}
  have eq t (ht : t ∈ T) :
      (A t).indicator (fun x => f x - t) =ᵐ[μ] (fun x => max (f x - t) 0) := by
    have hA : MeasurableSet (A t) := measurableSet_lt measurable_const hm
    have hi := hf.sub (integrable_const t)
    have hle : (A t).indicator (fun x => f x - t) ≤ᵐ[μ] (fun x => max (f x - t) 0) := by
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ A t <;> simp [hx]
    have hi' : Integrable (fun x => max (f x - t) 0) μ := hi.sup (integrable_const 0)
    apply (integral_eq_iff_of_ae_le (hi.indicator hA) hi' hle).mp
    apply (integral_mono_ae (hi.indicator hA) hi' hle).antisymm
    have eqfun : (fun x => max (g x - t) 0) = (A t).indicator (fun x => g x - t) := by
      ext x
      by_cases hx : x ∈ A t
      · rw [indicator_of_mem hx, max_eq_left (sub_nonneg.mpr (show t < _ from hx).le)]
      rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]
    refine (hcall t (hTS ht)).trans_eq ?_
    change _ = ∫ x, (A t).indicator (fun x => f x - t) x ∂μ
    rw [eqfun, integral_indicator hA, integral_indicator hA,
      integral_sub hf.integrableOn (integrable_const t),
      integral_sub hg.integrableOn (integrable_const t), hmean t]
  filter_upwards [(ae_ball_iff hTc).mpr eq] with x hx
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · obtain ⟨t, ht, hft, htg⟩ := hTd.exists_between h
    specialize hx t ht
    rw [indicator_of_mem (show x ∈ A t from htg)] at hx
    cash only [hx, hft]
  · exact h
  · obtain ⟨t, ht, hgt, htf⟩ := hTd.exists_between h
    specialize hx t ht
    rw [indicator_of_notMem (show x ∉ A t from hgt.not_gt)] at hx
    cash only [hx, htf]

end OAI.NumberTheory.BSD
