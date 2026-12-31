module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wallet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Pay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Specialization fees

Request at target Y: Pay the gap to Y, integrated after specialization
along a return "route" (finite set of primes, simple depth schedule).
Equivalent to paying the ordinary gap at a rate equal to the total duration,
with a nonnegative discount given by integrated loss.

Below we compare the savings to available wallet balances, and control
perturbations with constant exactly total duration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory
open scoped Topology Ac

variable {R : Arith} {P : PrimePlaces R} {G : Type*}

namespace Sample

structure Route (s : Sample P G) where
  W : Finset Nat.Primes
  depth : SimpleFunc (PPoint P) ℝ

namespace Route

variable {s : Sample P G} (r : s.Route) (A : R.Bundle)

abbrev weight : Measure (PPoint P) := s.weight r.W
abbrev clock (q : PPoint P) := max (r.depth q) 0

def duration : ℝ :=
  ∫ q, r.clock q ∂r.weight

def loss (X Y : A.Cut) (q : PPoint P) : ℝ :=
  q.lossMap (r.depth q) A A (aid _) X Y

def cost (X Y : A.Cut) (q : PPoint P) : ℝ :=
  q.scaledGap (P.spDepth q.1 (r.depth q) A X) (P.spDepth q.1 (r.depth q) A Y)

def saving (X Y : A.Cut) : ℝ :=
  ∫ q, r.loss A X Y q ∂r.weight

def fee (X Y : A.Cut) : ℝ :=
  ∫ q, r.cost A X Y q ∂r.weight

lemma exists_bound : ∃ b, ∀ q, r.depth q ≤ b := by
  obtain ⟨b,h⟩ := r.depth.finite_range.bddAbove
  exact ⟨b, fun q => h (Set.mem_range_self _)⟩

lemma clock_nonneg (q : PPoint P) : 0 ≤ r.clock q := le_max_right ..

lemma duration_nonneg : 0 ≤ r.duration :=
  integral_nonneg r.clock_nonneg

lemma integrable_clock : Integrable r.clock r.weight :=
  (r.depth.integrable_of_isFiniteMeasure).sup (integrable_const _)

lemma loss_eq (X Y : A.Cut) (q : PPoint P) :
    r.loss A X Y q = r.clock q * gap X Y - r.cost A X Y q := by
  rw [loss, PPoint.lossMap_eq, Arith.Bundle.map_aid, Mor.aid_push, AF.map_aid, Mor.aid_push]
  rfl

lemma cost_eq (X Y : A.Cut) (q : PPoint P) :
    r.cost A X Y q = r.clock q * gap X Y - r.loss A X Y q := by
  rw [r.loss_eq, sub_sub_cancel]

lemma cost_nonneg (X Y : A.Cut) (q : PPoint P) :
    0 ≤ r.cost A X Y q :=
  div_nonneg (q.evaluation.gap_nonneg ((P.place q.1).isLocal_reduce ..) ..)
    (deltaPrime_positive _).le

lemma cost_triangle (X Y Z : A.Cut) (q : PPoint P) :
    r.cost A X Z q ≤ r.cost A X Y q + r.cost A Y Z q := by
  simp only [cost, PPoint.scaledGap, ← add_div]
  exact div_le_div_of_nonneg_right (q.evaluation.gap_triangle
    ((P.place q.1).isLocal_reduce ..) ..) (deltaPrime_positive _).le

lemma measurable_loss (X Y : A.Cut) : Measurable (r.loss A X Y) := by
  intro S hS
  have he : (r.loss A X Y) ⁻¹' S =
      ⋃ b ∈ Set.range r.depth,
        r.depth ⁻¹' {b} ∩ (fun q : PPoint P => q.lossMap b A A (aid _) X Y) ⁻¹' S := by
    ext q
    rw [Set.mem_iUnion₂]
    constructor
    · exact fun h => ⟨_, Set.mem_range_self _, rfl, h⟩
    · rintro ⟨b, _, hb, h⟩
      change r.depth q = b at hb
      subst b
      exact h
  rw [he]
  exact MeasurableSet.biUnion r.depth.finite_range.countable (fun b _ =>
    (r.depth.measurable (measurableSet_singleton b)).inter (PPoint.measurable_lossMap _ _ _ _ X Y hS))

lemma fee_nonneg (X Y : A.Cut) : 0 ≤ r.fee A X Y := integral_nonneg (r.cost_nonneg A X Y)

variable [MeasurableSpace G] [Arith.EvalRank] (hs : s.Sound)
include hs

lemma ae_loss_nonneg (X Y : A.Cut) : 0 ≤ᵐ[r.weight] r.loss A X Y :=
  (hs.ae_good r.W).mono fun q h => q.lossMap_nonneg _ _ _ _ h ..

lemma saving_nonneg (X Y : A.Cut) : 0 ≤ r.saving A X Y :=
  integral_nonneg_of_ae (r.ae_loss_nonneg A hs ..)

lemma integrable_loss (X Y : A.Cut) : Integrable (r.loss A X Y) r.weight := by
  refine (r.integrable_clock.mul_const (gap X Y)).mono'
    ((r.measurable_loss A X Y).aestronglyMeasurable) ?_
  filter_upwards [r.ae_loss_nonneg A hs X Y] with q h
  rw [Real.norm_of_nonneg h, loss_eq]
  exact sub_le_self _ (r.cost_nonneg ..)

lemma integrable_cost (X Y : A.Cut) : Integrable (r.cost A X Y) r.weight := by
  rw [funext (r.cost_eq A X Y)]
  exact (r.integrable_clock.mul_const _).sub (r.integrable_loss A hs ..)

lemma fee_add_saving (X Y : A.Cut) :
    r.fee A X Y + r.saving A X Y = r.duration * gap X Y := by
  rw [fee, saving, duration,
    ← integral_add (r.integrable_cost A hs ..) (r.integrable_loss A hs ..)]
  simp_rw [loss_eq, add_sub_cancel]
  exact integral_mul_const ..

lemma fee_le (X Y : A.Cut) : r.fee A X Y ≤ r.duration * gap X Y :=
  (r.fee_add_saving A hs X Y).symm ▸ le_add_of_nonneg_right (r.saving_nonneg A hs X Y)

lemma fee_triangle (X Y Z : A.Cut) : r.fee A X Z ≤ r.fee A X Y + r.fee A Y Z := by
  unfold fee
  rw [← integral_add (r.integrable_cost A hs ..) (r.integrable_cost A hs ..)]
  exact integral_mono (r.integrable_cost A hs ..)
    ((r.integrable_cost A hs ..).add (r.integrable_cost A hs ..)) (r.cost_triangle A X Y Z)

lemma saving_sub_le (X Y X' Y' : A.Cut) :
    r.saving A X Y - r.saving A X' Y' ≤ r.duration * (dist X X' + dist Y Y') := by
  rw [saving, saving, duration, ← integral_mul_const,
    ← integral_sub (r.integrable_loss A hs ..) (r.integrable_loss A hs ..)]
  refine integral_mono_ae ((r.integrable_loss A hs ..).sub (r.integrable_loss A hs ..))
    (r.integrable_clock.mul_const _) ?_
  exact (hs.ae_good r.W).mono fun q h => q.lossMap_sub_le _ _ _ _ h ..

lemma saving_le_walletMap {b : ℝ} (h : ∀ q, r.depth q ≤ b) (X Y : A.Cut) :
    r.saving A X Y ≤ s.walletMap r.W b A A (aid _) X Y :=
  integral_mono_ae (r.integrable_loss A hs X Y) (hs.integrable_lossMap ..)
    ((hs.ae_good r.W).mono fun q hg => q.lossMap_mono _ _ _ _ hg _ _ (h q))

lemma saving_eq_zero {X Y : A.Cut} (h : Y ≤ X) : r.saving A X Y = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hs.ae_good r.W] with q hg
  rw [Pi.zero_apply, loss, PPoint.lossMap, Arith.Place.Eval.lossMap_eq_gap,
    Arith.Bundle.map_aid, Mor.aid_push, sup_eq_left.mpr h,
    AF.map_aid, Mor.aid_push, q.evaluation.gap_of_le le_sup_left, zero_div]

lemma defect (X Y Z : A.Cut) :
    r.fee A (X ⊔ Y) Z + r.fee A (X ⊓ Y) Z ≤
      r.fee A X Z + r.fee A Y Z + r.saving A X Y := by
  unfold fee saving
  have hi := r.integrable_cost A hs
  rw [← integral_add' (hi ..) (hi ..), ← integral_add' (hi ..) (hi ..),
    ← integral_add' ((hi ..).add (hi ..)) (r.integrable_loss A hs ..)]
  apply integral_mono_ae ((hi ..).add (hi ..)) (((hi ..).add (hi ..)).add (r.integrable_loss A hs ..))
  filter_upwards [hs.ae_good r.W] with q hg
  simp only [Pi.add_apply, cost, PPoint.scaledGap, loss, PPoint.lossMap, ← add_div,
    Arith.Place.Eval.lossMap_aid]
  exact div_le_div_of_nonneg_right (q.evaluation.fee_le ..) (deltaPrime_positive _).le

end Route

variable [MeasurableSpace G] [Arith.EvalRank] [Arith.Excess R] {s : Sample P G}

/-- Wallet on one bundle (identity map). -/
abbrev wallet (s : Sample P G) (W : Finset Nat.Primes) (b : ℝ) (A : R.Bundle) : A.Cut → A.Cut → ℝ :=
  s.walletMap W b A A (aid _)

lemma Sound.wallet_d (hs : s.Sound) (W : Finset Nat.Primes) (b : ℝ) (A : R.Bundle) (X Y : A.Cut) :
    A.d X + A.d Y + ↑(s.wallet W b A X Y) ≤ A.d (X ⊔ Y) + A.d (X ⊓ Y) := by
  by_cases hx : A.Rational X
  · by_cases hy : A.Rational Y
    · have h := hs.walletMap_le W b A A (aid _) hx hy
      rw [Arith.Bundle.map_aid, Mor.aid_push, Mor.aid_pull] at h
      rw [hx.d_eq, hy.d_eq, (hx.sup hy).d_eq, (hx.inf hy).d_eq] at h ⊢
      simp only [EReal.toReal_coe] at h
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        add_comm _ (s.wallet ..), ← add_assoc, add_right_comm]
      exact le_sub_iff_add_le.mp (le_sub_iff_add_le.mp h)
    · rw [Arith.Bundle.d_eq_bot.mpr hy, EReal.add_bot, EReal.bot_add]
      exact bot_le
  · rw [Arith.Bundle.d_eq_bot.mpr hx, EReal.bot_add, EReal.bot_add]
    exact bot_le

lemma Route.saving_d (r : s.Route) (A : R.Bundle) (hs : s.Sound) (X Y : A.Cut) :
    A.d X + A.d Y + ↑(r.saving A X Y) ≤ A.d (X ⊔ Y) + A.d (X ⊓ Y) := by
  obtain ⟨b,h⟩ := r.exists_bound
  exact le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (r.saving_le_walletMap A hs h X Y)))
    (hs.wallet_d ..)

end Sample

lemma Arith.Bundle.Pays.inf_route [MeasurableSpace G] [Arith.EvalRank] [Arith.Excess R]
    {s : Sample P G} {A : R.Bundle} {X Y : ℝ → A.Cut} {p q : ℝ → ℝ}
    (hx : A.Pays X p) (hy : A.Pays Y q) (hA : A.Neutral) (hs : s.Sound) (r : ℝ → s.Route)
    (h : ∃ C, ∀ᶠ n in atTop, (r n).duration ≤ C) :
    A.Pays (fun n => X n ⊓ Y n) (fun n => p n + q n + (r n).saving A (X n) (Y n)) := by
  intro ε hε
  obtain ⟨C,hC⟩ := h
  have hnn : 0 ≤ C := let ⟨_, hi⟩ := hC.exists; (r _).duration_nonneg.trans hi
  obtain ⟨δ,hδ,hsmall⟩ : ∃ δ > (0:ℝ), (1+C)*(δ+δ) ≤ ε :=
    ⟨(ε / (1+C))/2, by positivity, by rw [add_halves, mul_div_cancel₀ _ (by positivity)]⟩
  filter_upwards [hC, hx δ hδ, hy δ hδ] with n hc hx' hy'
  obtain ⟨U, hu, hdu⟩ := hx'
  obtain ⟨V, hv, hdv⟩ := hy'
  refine ⟨U ⊓ V, ?_, ?_⟩
  · have hdist :
        dist (X n ⊔ Y n) (U ⊔ V) + dist (X n ⊓ Y n) (U ⊓ V) ≤
          dist (X n) U + dist (Y n) V := rdist_sup_add_rdist_inf ..
    exact le_trans (le_add_of_nonneg_left dist_nonneg) (hdist.trans ((add_le_add hu hv).trans
      ((le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hnn)).trans hsmall)))
  · have he := ((r n).saving_sub_le A hs (X n) (Y n) U V).trans
      (mul_le_mul hc (add_le_add hu hv) (by positivity) hnn)
    apply le_trans _ (((r n).saving_d A hs U V).trans (add_le_of_nonpos_left (hA.nonpos _)))
    apply le_trans _ (add_le_add (add_le_add hdu hdv) le_rfl)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [hsmall, he]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
