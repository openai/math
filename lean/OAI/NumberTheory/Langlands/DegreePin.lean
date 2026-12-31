module

public import OAI.NumberTheory.Langlands.DegreeTensorDefs
public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.Probability.Langlands.CallConvolution
import OAI.MeasureTheory.Langlands.ReverseFatou
import OAI.NumberTheory.Langlands.Supermodular.Penalty

/-!
# Pinning in a convolution bound

An organization of P1 measurements reverse grid and ambient tilt regularization.

Pin an interval on the left, on both sides of the convolution inequality,
using two large bonus terms for its endpoints. At suitably shifted strike,
penalized profit (subtract the appropriate offset) tends to the supremum on
the interval; this is the supermodular penalty lemma. Write convolution
as an integral of calls, so we can take this limit under the integral via
reverse Fatou.

* For a singleton, get upper bound on joint degree of a cylinder.
  Even for degree −∞.
* For any interval with finite endpoints, if cylinder formulas hold there,
  this gives a convolution upper bound between the slices.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
open scoped NNReal

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Pin an interval by bonuses at both ends (and a suitable strike shift). -/
def CutTilt.pin (a b : L) (r : ℝ≥0) : CutTilt L :=
  [(r, a), (r, b)]

namespace Degree

variable (D : Degree L) (a b : L) (r : ℝ≥0)

def pin (a b : L) (r : ℝ≥0) : Degree L :=
  D + (CutTilt.pin a b r).degree

def pinProfit (a b : L) (r : ℝ≥0) (t : ℝ) : ℝ :=
  (D.pin a b r).profit (t + r) - r * rk a

theorem pin_net (t : ℝ) (x : L) :
    (D.pin a b r).net (t+r) x - ↑(r * rk a) =
      D.net t x + ↑(r * -(gap a x + gap x b)) := by
  rw [pin, net, net, add_apply, CutTilt.degree_apply]
  simp only [CutTilt.pin, CutTilt.bonus_cons, CutTilt.bonus_nil, gap, inf_comm x a]
  simp only [sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
  congr 2
  ring

theorem coe_pinProfit (t : ℝ) :
    ↑(D.pinProfit a b r t) =
      ⨆ x, D.net t x + ↑(r * -(gap a x + gap x b)) := by
  rw [pinProfit, EReal.coe_sub]
  simp_rw [← pin_net]
  exact (le_iSup_of_le ((D.pin a b r).hn.ge (t+r)) (by rw [net_hn_ge])).antisymm
    (iSup_le fun x => add_le_add ((D.pin a b r).net_le_profit _ x) le_rfl)

theorem pinProfit_le (t : ℝ) : D.pinProfit a b r t ≤ D.profit t := by
  rw [← EReal.coe_le_coe_iff, coe_pinProfit]
  refine iSup_le fun x => (add_le_of_nonpos_right ?_).trans (D.net_le_profit t x)
  exact EReal.coe_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos r.coe_nonneg
    (neg_nonpos.mpr (add_nonneg (gap_nonneg ..) (gap_nonneg ..))))

theorem le_pinProfit (t : ℝ) {x : L} (hx : x ∈ Set.Icc a b) :
    D.net t x ≤ ↑(D.pinProfit a b r t) := by
  rw [coe_pinProfit]
  exact le_iSup_of_le x (by simp [gap_eq_zero.mpr hx.1, gap_eq_zero.mpr hx.2])

theorem net_usc [MetricSpace L] [RankMetric L] (t : ℝ) : UpperSemicontinuous (D.net t) := by
  have eq : D.net t = fun x => (D + (flat (-t) : Degree L)) x := by
    ext x
    simp [net, sub_eq_add_neg]
  rw [eq]
  exact (D + (flat (-t) : Degree L)).upperSemicontinuous

open scoped RankMetric in
theorem tendsto_pinProfit (t : ℝ) :
    Tendsto (fun r => (D.pinProfit a b r t : EReal)) atTop
      (𝓝 (⨆ x ∈ Set.Icc a b, D.net t x)) := by
  let := Ranked.metricSpace L
  let p x := (↑(-(gap a x + gap x b)) : EReal)
  have pc : Continuous p :=
    continuous_coe_real_ereal.comp
      (((continuous_gap.comp (continuous_const.prodMk continuous_id)).add
        (continuous_gap.comp (continuous_id.prodMk continuous_const))).neg)
  have ps : Supermodular p := by
    intro x y
    unfold p
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [gap, inf_comm a]
    have ha := supermodular_rk_inf a x y
    have hb := supermodular_rk_inf b x y
    linarith [rk_sup_add_rk_inf x y]
  have p0 (x) : p x ≤ 0 :=
    EReal.coe_nonpos.mpr (neg_nonpos.mpr (add_nonneg (gap_nonneg ..) (gap_nonneg ..)))
  have pp (x) : x ∈ Set.Icc a b ↔ p x = 0 := by
    simp only [p, EReal.coe_eq_zero, neg_eq_zero, add_eq_zero_iff_of_nonneg
      (gap_nonneg ..) (gap_nonneg ..), gap_eq_zero, Set.mem_Icc]
  simp_rw [coe_pinProfit, EReal.coe_mul, pp]
  exact ((D.net_supermod t).tendsto_penalty (D.net_usc t)
    ⟨_,D.net_le_profit t⟩ ps pc.upperSemicontinuous p0).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)

end Degree

variable {M N : Type*}
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]

namespace Degree

open Probability.Langlands

variable (D : Degree L) (E : Degree M)

/-- Convolution call as integral of profits. -/
theorem call_conv_eq (t : ℝ) :
    callPayoff (D.hn.law ∗ E.hn.law) t = ∫ y, D.profit (t-y) ∂E.hn.law := by
  rw [callPayoff_conv D.hn_l1 E.hn_l1]
  simp only [D.profit_eq_callPayoff]

private theorem int_profit (t : ℝ) :
    Integrable (fun y => D.profit (t-y)) E.hn.law := by
  simp_rw [D.profit_eq_callPayoff]
  exact integrable_callPayoff_sub D.hn_l1 E.hn_l1 t

end Degree

namespace IndepPair

open MeasureTheory.Langlands Langlands

variable (P : IndepPair L M N)
  (D : Degree L) (E : Degree M) (H : Degree N)

/-- Call upper bound with pins (each endpoint gets the same bonus). -/
def PinUpper (a b : L) : Prop :=
  ∀ r : ℝ≥0,
    (D.pin a b r).CallUpper E (H.pin (P.left a) (P.left b) r)

variable {P D E H} {a b : L}

theorem PinUpper.transfer (hp : P.PinUpper D E H a b) (t : ℝ)
    {g : ℝ → ℝ} (hg : Integrable g E.hn.law)
    (hle : ∀ y, ∀ x ∈ Set.Icc a b, D.net (t - y) x ≤ ↑(g y)) {z : N}
    (hz : z ∈ Set.Icc (P.left a) (P.left b)) :
    H.net t z ≤ ↑(∫ y, g y ∂E.hn.law) := by
  let f r y := D.pinProfit a b r (t-y)
  have feq (r : ℝ≥0) (y) : f r y = (D.pin a b r).profit (t + r - y) - r * rk a := by
    simp only [f, Degree.pinProfit, sub_eq_add_neg, add_right_comm t (-y)]
  have hf r : Integrable (f r) E.hn.law := by
    rw [funext (feq r)]
    exact ((D.pin ..).int_profit E _).sub (integrable_const _)
  have hlim y : limsup (fun r => (f r y : EReal)) atTop ≤ ↑(g y) := by
    rw [(D.tendsto_pinProfit a b (t-y)).limsup_eq]
    exact iSup₂_le (hle y)
  have hl : H.net t z ≤ limsup (fun r => eIntegral E.hn.law (fun y => ↑(f r y))) atTop := by
    rw [← limsup_const (f := atTop (α := ℝ≥0)) (b := H.net t z)]
    refine limsup_le_limsup (.of_forall fun r => ?_)
    refine (H.le_pinProfit _ _ r t hz).trans ?_
    rw [eIntegral_coe (hf r), EReal.coe_le_coe_iff, funext (feq r),
      integral_sub ((D.pin ..).int_profit E _) (integrable_const _),
      integral_const, smul_eq_mul, Score.law_real_univ,
      ← Degree.call_conv_eq, Degree.pinProfit, P.rk_left]
    exact sub_le_sub (hp r _) (by ring_nf; exact le_rfl)
  rw [← eIntegral_coe hg]
  let k y := max (g y) (D.profit (t-y))
  have hk : Integrable k E.hn.law := hg.sup (D.int_profit E t)
  refine hl.trans (limsup_eIntegral_le (fun r => (hf r).upperIntegrable.1)
    hg.upperIntegrable.1 (fun _ => hk) hk ?_ ?_
    (.of_forall fun _ => tendsto_const_nhds) tendsto_const_nhds (.of_forall hlim))
  · exact fun r => .of_forall fun _ =>
      EReal.coe_le_coe_iff.mpr ((D.pinProfit_le ..).trans (le_max_right ..))
  · exact .of_forall fun _ => EReal.coe_le_coe_iff.mpr (le_max_left ..)

/-- Lift a constant plus an integrable correction. -/
private theorem transfer_add (hp : P.PinUpper D E H a b) (t c : ℝ)
    {g : ℝ → ℝ} (hg : Integrable g E.hn.law)
    (hle : ∀ y, ∀ x ∈ Set.Icc a b, D.net (t-y) x ≤ ↑(g y + (c + y * rk a))) {z : N}
    (hz : z ∈ Set.Icc (P.left a) (P.left b)) :
    H.net t z ≤ ↑((∫ y, g y ∂E.hn.law) + (c * rk (⊤ : M) + E.total * rk a)) := by
  have him : (∫ y, y ∂E.hn.law) = E.total := E.mean_hn
  have iy : Integrable (fun y => y * rk a) E.hn.law :=
    Integrable.mul_const E.hn_l1 _
  have ic : Integrable (fun y => c + y * rk a) E.hn.law := (integrable_const c).add iy
  have h := hp.transfer t (hg.add ic) hle hz
  change H.net t z ≤ ↑(∫ y, g y + (c + y * rk a) ∂E.hn.law) at h
  rwa [integral_add hg ic, integral_add (integrable_const c) iy, integral_const,
    smul_eq_mul, Score.law_real_univ, mul_comm _ c, integral_mul_const, him] at h

private theorem close_affine {x y : EReal} {u v : ℝ}
    (hx : x ≠ ⊤) (h : ∀ c : ℝ, x ≤ c → y ≤ ↑(c * u + v)) :
    y ≤ x * ↑u + ↑v := by
  induction x with
  | top => contradiction
  | coe x =>
    rw [← EReal.coe_mul, ← EReal.coe_add]
    exact h x le_rfl
  | bot =>
    by_cases hu : u = 0
    · simpa [hu] using h 0 bot_le
    by_contra! e
    obtain ⟨z,_,hz⟩ := EReal.exists_between_coe_real e
    have hh := h ((z-v)/u) bot_le
    rw [div_mul_cancel₀ _ hu, sub_add_cancel] at hh
    exact hz.not_ge hh

theorem PinUpper.left_le (hp : P.PinUpper D E H a a) :
    H (P.left a) ≤ D a * ↑(rk (⊤ : M)) + E ⊤ * ↑(rk a) := by
  rw [← E.coe_total, ← EReal.coe_mul]
  refine close_affine (D.ne_top _) fun c hc => ?_
  have hle (y) (x) (hx : x ∈ Set.Icc a a) :
      D.net (0-y) x ≤ ↑(0 + (c + y * rk a)) := by
    have := hx.2.antisymm hx.1
    rw [Degree.net, this, zero_add, zero_sub, neg_mul, EReal.coe_neg, EReal.coe_add,
      sub_eq_add_neg, neg_neg]
    exact add_le_add hc le_rfl
  simpa using transfer_add hp 0 c (integrable_const 0) hle (show P.left a ∈ _ from ⟨le_rfl,le_rfl⟩)

theorem PinUpper.slice (hp : P.PinUpper D E H a b)
    (hl : D a * ↑(rk (⊤ : M)) + E ⊤ * ↑(rk a) ≤ H (P.left a))
    (hab : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥)
    (ha' : H (P.left a) ≠ ⊥) (hb' : H (P.left b) ≠ ⊥) :
    (D.slice hab ha hb).CallUpper E
      (H.slice (OrderHomClass.monotone P.left hab) ha' hb') := by
  intro t
  rw [Degree.call_conv_eq]
  let c := (D a).toReal - t * rk a
  have hc : (c : EReal) = D.net t a := by
    rw [Degree.net, ← D.coe_of_ne_bot ha, ← EReal.coe_sub]
  have off : ↑(c * rk (⊤ : M) + E.total * rk a) ≤ H.net t (P.left a) := by
    rw [Degree.net, rk_left, sub_eq_add_neg]
    refine le_trans ?_ (add_le_add hl le_rfl)
    rw [← E.coe_total, ← D.coe_of_ne_bot ha]
    simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    exact le_of_eq (by unfold c; ring)
  let T := D.slice hab ha hb
  have he (y x) (hx : x ∈ Set.Icc a b) :
      D.net (t-y) x ≤ ↑(T.profit (t-y) + (c + y * rk a)) := by
    have hu : D.net (t-y) a = ↑(c + y * rk a) := by
      rw [D.net_shift _ t, sub_sub_cancel, EReal.coe_add, hc]
    have h := T.net_le_profit (t-y) ⟨x,hx.1,hx.2⟩
    rw [Degree.net_slice, hu] at h
    rw [EReal.coe_add, ← @EReal.sub_add_cancel (D.net (t-y) x) (c + y * rk a)]
    exact add_le_add h le_rfl
  refine Degree.profit_le _ fun z => ?_
  have h := transfer_add hp t c (T.int_profit E t) he (z := z.val) ⟨z.lower,z.upper⟩
  rw [EReal.coe_add] at h
  rw [Degree.net_slice, sub_eq_add_neg]
  refine (add_le_add h (EReal.neg_le_neg_iff.mpr off)).trans ?_
  rw [← sub_eq_add_neg, ← EReal.coe_add, ← EReal.coe_sub, add_sub_cancel_right]

end IndepPair
end OAI.NumberTheory.Langlands
