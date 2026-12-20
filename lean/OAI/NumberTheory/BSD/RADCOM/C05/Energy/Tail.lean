module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TailDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Moment2
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law

/-!
# Energy tails

Energy is the integral of calls on positive strikes and puts on negative strikes.
This file handles the score-law side of the identity, also providing estimates,
strictness and notation for truncated energies (`head`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
namespace SLaw
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {a b : SLaw} {r s t : ℝ}

/-- Call + put at symmetric strikes. -/
def fee (a : SLaw) (t : ℝ) : ℝ := a.call t + a.put (-t)

lemma fee_nonneg (a : SLaw) (t : ℝ) : 0 ≤ a.fee t :=
  add_nonneg (a.call_nonneg _) (a.put_nonneg _)

lemma fee_antitone (a : SLaw) : Antitone a.fee :=
  a.call_antitone.add (a.put_monotone.comp_antitone (fun _ _ => neg_le_neg))

lemma fee_continuous (a : SLaw) : Continuous a.fee :=
  a.call_continuous.add (a.put_continuous.comp continuous_neg)

lemma fee_zero (a : SLaw) : a.fee 0 = a.dev 0 := by simp [fee, call_add_put]

private lemma payoff (ht : 0 ≤ t) (x : ℝ) :
    max (x-t) 0 + max (-t-x) 0 = max (|x|-t) 0 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, max_eq_right (by linarith : -t-x ≤ 0), add_zero]
  · rw [abs_of_nonpos h, max_eq_right (by linarith : x-t ≤ 0), zero_add]
    congr 1
    ring

lemma payoff_int (a : SLaw) (ht : 0 ≤ t) : Integrable (fun x => max (|x|-t) 0) a.μ := by
  simp_rw [← payoff ht]
  exact (a.call_int t).add (a.put_int (-t))

lemma fee_eq (a : SLaw) (ht : 0 ≤ t) : a.fee t = ∫ x, max (|x|-t) 0 ∂a.μ := by
  simp_rw [← payoff ht]
  rw [integral_add (a.call_int _) (a.put_int _)]
  rfl

lemma integral_gap (r x : ℝ) : ∫ t in r..x, (x - t) = (x-r)^2 / 2 := by
  have h := intervalIntegral.integral_comp_sub_left (a := r) (b := x) (fun t => t) (x+r)
  rw [add_sub_cancel_left, add_sub_cancel_right] at h
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul] at h ⊢
  linarith

private lemma lintegral_pospart (r x : ℝ) :
    ∫⁻ t in Ioi r, ENNReal.ofReal (max (x-t) 0) = ENNReal.ofReal ((max (x-r) 0)^2/2) := by
  have zero (z) (hz : x ≤ z) :
      ∫⁻ t in Ioi z, ENNReal.ofReal (max (x-t) 0) = 0 := by
    refine Eq.trans ?_ (lintegral_zero (μ := volume.restrict (Ioi z)))
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [max_eq_right (sub_nonpos.mpr (hz.trans (le_of_lt ht)))]
  rcases le_total x r with h|h
  · rw [zero _ h, max_eq_right (sub_nonpos.mpr h)]
    simp
  rw [max_eq_left (sub_nonneg.mpr h), ← integral_gap, intervalIntegral.integral_of_le h,
    ← Ioc_union_Ioi_eq_Ioi h, lintegral_union measurableSet_Ioi (disjoint_left.mpr
      (fun _ ht => not_lt_of_ge ht.2)), zero _ le_rfl, add_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun t => x - t)
      ((continuous_const.sub continuous_id').integrableOn_Ioc)]
  · simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using sub_nonneg.mpr ht.2

lemma tail_def (a : SLaw) (r : ℝ) :
    a.tail r = ∫⁻ t in Ioi r, ENNReal.ofReal (a.fee t) := rfl

lemma tail_eq (a : SLaw) (hr : 0 ≤ r) :
    a.tail r = ∫⁻ x, ENNReal.ofReal ((max (|x|-r) 0)^2/2) ∂a.μ := by
  simp_rw [← lintegral_pospart]
  rw [tail_def, lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := hr.trans (le_of_lt ht)
  rw [a.fee_eq ht', ofReal_integral_eq_lintegral_ofReal (a.payoff_int ht')
    (.of_forall fun _ => le_max_right _ _)]

lemma tail_zero (a : SLaw) : a.tail 0 = a.moment2 / 2 := by
  rw [a.tail_eq le_rfl, moment2, div_eq_mul_inv, ← lintegral_mul_const' _ _ (by simp)]
  simp [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
  rfl

lemma tail_antitone (a : SLaw) : Antitone a.tail :=
  fun _ _ h => lintegral_mono_set (Ioi_subset_Ioi h)

lemma tail_split (a : SLaw) (h : r ≤ s) :
    a.tail r = (∫⁻ t in Ioc r s, ENNReal.ofReal (a.fee t)) + a.tail s := by
  rw [tail_def, tail_def, ← Ioc_union_Ioi_eq_Ioi h]
  exact lintegral_union measurableSet_Ioi (disjoint_left.mpr (fun _ ht => not_lt_of_ge ht.2))

lemma tail_ne_top_iff : a.tail r ≠ ∞ ↔ a.Square := by
  have split {s t : ℝ} (h : s ≤ t) : a.tail s ≠ ∞ ↔ a.tail t ≠ ∞ := by
    rw [a.tail_split h, ← ofReal_integral_eq_lintegral_ofReal
      a.fee_continuous.integrableOn_Ioc (.of_forall fun x => a.fee_nonneg x)]
    simp
  trans a.tail 0 ≠ ∞
  · exact (le_total r 0).elim (fun h => split h) (fun h => (split h).symm)
  · simp [tail_zero, square_iff, ENNReal.div_eq_top]

lemma Square.tail_ne_top (ha : a.Square) (r) : a.tail r ≠ ∞ := tail_ne_top_iff.mpr ha

lemma int_fee_iff : IntegrableOn a.fee (Ioi r) ↔ a.Square := by
  rw [← tail_ne_top_iff (r := r), tail_def, ← lt_top_iff_ne_top,
    ← hasFiniteIntegral_iff_ofReal (.of_forall fun x => a.fee_nonneg x)]
  exact ⟨fun h => h.2, fun h => ⟨a.fee_continuous.aestronglyMeasurable, h⟩⟩

lemma Square.int_fee (ha : a.Square) (r) : IntegrableOn a.fee (Ioi r) := int_fee_iff.mpr ha

lemma Square.int_call (ha : a.Square) (r) : IntegrableOn a.call (Ioi r) :=
  (ha.int_fee r).mono' a.call_continuous.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (a.call_nonneg x)]
    exact le_add_of_nonneg_right (a.put_nonneg _))

lemma Square.int_put_neg (ha : a.Square) (r) :
    IntegrableOn (fun x => a.put (-x)) (Ioi r) :=
  (ha.int_fee r).mono' (a.put_continuous.comp continuous_neg).aestronglyMeasurable
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (a.put_nonneg (-x))]
      exact le_add_of_nonneg_left (a.call_nonneg _))

lemma tailReal_def (a : SLaw) (r) : a.tailReal r = ∫ t in Ioi r, a.fee t := rfl

lemma toReal_tail (a : SLaw) (r) : (a.tail r).toReal = a.tailReal r :=
  (integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => a.fee_nonneg x)
    a.fee_continuous.aestronglyMeasurable).symm

lemma Square.ofReal_tailReal (ha : a.Square) (r) :
    ENNReal.ofReal (a.tailReal r) = a.tail r := by
  rw [← toReal_tail, ENNReal.ofReal_toReal (ha.tail_ne_top r)]

lemma tailReal_zero (a : SLaw) : a.tailReal 0 = a.ms / 2 := by
  simp [← toReal_tail, tail_zero]

lemma tailReal_nonneg (a : SLaw) (r) : 0 ≤ a.tailReal r :=
  integral_nonneg a.fee_nonneg

lemma tailReal_eq (a : SLaw) (hr : 0 ≤ r) :
    a.tailReal r = ∫ x, (max (|x|-r) 0)^2/2 ∂a.μ := by
  rw [← toReal_tail, tail_eq _ hr, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x => by positivity) (by fun_prop)]

lemma Square.tailReal_int (ha : a.Square) (hr : 0 ≤ r) :
    Integrable (fun x => (max (|x|-r) 0)^2/2) a.μ := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (.of_forall fun x => by positivity)).mpr ?_⟩
  rw [← tail_eq _ hr]
  exact (ha.tail_ne_top _).lt_top

lemma Square.tailReal_antitone (ha : a.Square) : Antitone a.tailReal := by
  intro r s h
  rw [← toReal_tail, ← toReal_tail]
  exact ENNReal.toReal_mono (ha.tail_ne_top _) (a.tail_antitone h)

lemma Square.tendsto_tailReal (ha : a.Square) : Tendsto a.tailReal atTop (𝓝 0) := by
  have h : ⋂ r : ℝ, Ioi r = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => lt_irrefl x (mem_iInter.mp hx x)
  simpa only [h, setIntegral_empty] using! tendsto_setIntegral_of_antitone
    (fun _ => measurableSet_Ioi) (fun _ _ => Ioi_subset_Ioi) ⟨0, ha.int_fee 0⟩

lemma Square.tendsto_tail (ha : a.Square) : Tendsto a.tail atTop (𝓝 0) := by
  simpa only [ha.ofReal_tailReal, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ha.tendsto_tailReal

/-- Truncated half mean square (in fee coordinates). -/
def head (a : SLaw) (r : ℝ) := ∫ t in Ioc 0 r, a.fee t

lemma head_nonneg (a : SLaw) (r) : 0 ≤ a.head r := integral_nonneg a.fee_nonneg

lemma ofReal_head (a : SLaw) (r) :
    ENNReal.ofReal (a.head r) = ∫⁻ t in Ioc 0 r, ENNReal.ofReal (a.fee t) :=
  ofReal_integral_eq_lintegral_ofReal a.fee_continuous.integrableOn_Ioc
    (.of_forall fun x => a.fee_nonneg x)

lemma head_add_tail (a : SLaw) (hr : 0 ≤ r) :
    ENNReal.ofReal (a.head r) + a.tail r = a.moment2 / 2 := by
  rw [ofReal_head, ← tail_split _ hr, tail_zero]

lemma Square.head_add_tailReal (ha : a.Square) (hr : 0 ≤ r) :
    a.head r + a.tailReal r = a.ms / 2 := by
  have h := congrArg ENNReal.toReal (a.head_add_tail hr)
  simpa [ENNReal.toReal_add ENNReal.ofReal_ne_top (ha.tail_ne_top r),
    ENNReal.toReal_ofReal (a.head_nonneg _), toReal_tail] using h

lemma Square.tendsto_head (ha : a.Square) : Tendsto a.head atTop (𝓝 (a.ms/2)) := by
  simpa using ((tendsto_const_nhds (x := a.ms/2)).sub ha.tendsto_tailReal).congr'
    (show (fun r => a.ms/2 - a.tailReal r) =ᶠ[atTop] a.head from by
      filter_upwards [eventually_ge_atTop 0] with r hr
      linarith [ha.head_add_tailReal hr])

lemma tendsto_ofReal_head (a : SLaw) :
    Tendsto (fun r => ENNReal.ofReal (a.head r)) atTop (𝓝 (a.moment2/2)) := by
  have h : ⋃ r : ℝ, Ioc 0 r = Ioi 0 := by ext; simp
  simpa only [ofReal_head, ← tail_zero, tail_def, Function.comp_def, h,
    withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioi] using
    tendsto_measure_iUnion_atTop (μ := volume.withDensity (fun t => ENNReal.ofReal (a.fee t)))
      (s := Ioc 0) (fun _ _ => Ioc_subset_Ioc_right)

lemma ofReal_head_le (a : SLaw) (r) : ENNReal.ofReal (a.head r) ≤ a.moment2 / 2 := by
  rw [ofReal_head, ← tail_zero]
  exact lintegral_mono_set Ioc_subset_Ioi_self

lemma Square.head_le (ha : a.Square) (r) : a.head r ≤ a.ms / 2 := by
  rw [← tailReal_zero, ← ENNReal.ofReal_le_ofReal_iff (a.tailReal_nonneg _),
    ha.ofReal_tailReal, tail_zero]
  exact ofReal_head_le ..

lemma head_le_dev (a : SLaw) (hr : 0 ≤ r) : a.head r ≤ r * a.dev 0 := calc
  _ ≤ ∫ _ in Ioc 0 r, a.fee 0 := setIntegral_mono_on a.fee_continuous.integrableOn_Ioc
    (integrableOn_const (by simp)) measurableSet_Ioc (fun t ht => a.fee_antitone ht.1.le)
  _ = _ := by simp [fee_zero, hr]

lemma tail_mono_fee (h : ∀ t, r ≤ t → a.fee t ≤ b.fee t) :
    a.tail r ≤ b.tail r := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ENNReal.ofReal_le_ofReal (h t (le_of_lt ht))

lemma moment2_mono_fee (h : ∀ t, 0 ≤ t → a.fee t ≤ b.fee t) :
    a.moment2 ≤ b.moment2 := by
  have ht := tail_mono_fee h
  rw [tail_zero, tail_zero, ENNReal.div_le_iff] at ht
  · rwa [ENNReal.div_mul_cancel (by simp) (by simp)] at ht
  all_goals simp

lemma moment2_mono (hc : a.CallLE b) (hp : a.PutLE b) : a.moment2 ≤ b.moment2 :=
  moment2_mono_fee fun _ _ => add_le_add (hc _) (hp _)

lemma Square.mono (hb : b.Square) (hc : a.CallLE b) (hp : a.PutLE b) : a.Square :=
  square_iff.mpr (ne_top_of_le_ne_top hb.moment2_ne_top (moment2_mono hc hp))

lemma Square.ms_mono (hb : b.Square) (hc : a.CallLE b) (hp : a.PutLE b) : a.ms ≤ b.ms := by
  simpa using ENNReal.toReal_mono hb.moment2_ne_top (moment2_mono hc hp)

lemma Square.strict_fee (hb : b.Square) (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ f t) (hle : ∀ t, f t ≤ b.fee t)
    (hi : b.tail r ≤ ∫⁻ t in Ioi r, ENNReal.ofReal (f t)) :
    EqOn f b.fee (Ici r) := by
  have le' (t) := ENNReal.ofReal_le_ofReal (hle t)
  have eq := ae_eq_of_ae_le_of_lintegral_le (.of_forall le')
    (ne_top_of_le_ne_top (hb.tail_ne_top r) (lintegral_mono le'))
    (by have := b.fee_continuous; fun_prop) hi
  have ae : f =ᵐ[volume.restrict (Ioi r)] b.fee := by
    filter_upwards [eq] with t ht
    exact (ENNReal.ofReal_eq_ofReal_iff (hf0 t) (b.fee_nonneg t)).mp ht
  rw [← closure_Ioi]
  exact (Measure.eqOn_open_of_ae_eq ae isOpen_Ioi hf.continuousOn
    b.fee_continuous.continuousOn).closure hf b.fee_continuous

lemma Square.eq_of_ms (hb : b.Square) (hm : a.mass = b.mass)
    (hc : a.CallLE b) (hp : a.PutLE b) (hs : b.ms ≤ a.ms) : a = b := by
  have ht : b.tail 0 ≤ a.tail 0 := by
    rw [tail_zero, tail_zero]
    exact ENNReal.div_le_div_right (by
      rw [← ofReal_ms hb, ← ofReal_ms (hb.mono hc hp)]
      exact ENNReal.ofReal_le_ofReal hs) _
  have he (t) (h : 0 ≤ t) : a.call t + a.put (-t) = b.call t + b.put (-t) :=
    hb.strict_fee _ a.fee_continuous a.fee_nonneg (fun _ => add_le_add (hc _) (hp _)) ht h
  have h0 := he 0 le_rfl
  rw [neg_zero] at h0
  have hmom : a.moment = b.moment := by
    linarith [a.parity 0, b.parity 0, hc 0, hp 0]
  refine call_ext fun t => le_antisymm (hc t) ?_
  rcases le_total 0 t with h|h
  · linarith [he t h, hp (-t)]
  have hu := he (-t) (neg_nonneg.mpr h)
  rw [neg_neg] at hu
  have hv := a.parity t
  rw [hm, hmom] at hv
  linarith [hc (-t), b.parity t]

end SLaw

end OAI.NumberTheory.BSD.RADCOM
