module

public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.Supermodular.Penalty
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The slope filtration of a degree

As in Paper 1 (`amb:slopes`). Core optimizer results here; see HNMean
for integrability, mean and call-payoff formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L)

/-- `x` optimizes net at strike `t`. -/
def IsOpt (t : ℝ) (x : L) : Prop :=
  D.net t x = D.profit t

theorem exists_isOpt (t : ℝ) : ∃ x, D.IsOpt t x := by
  let := Ranked.metricSpace L
  unfold IsOpt
  rw [coe_profit, net_eq]
  let E := D + flat (-t)
  obtain ⟨x, hx, -⟩ := (E.supermod.opt E.usc E.bounded).1
  exact ⟨x, hx⟩

theorem profit_lipschitz :
    LipschitzWith ⟨rk (⊤ : L), rk_nonneg _⟩ D.profit := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, mul_comm]
  exact D.abs_profit_sub_le ..

theorem profit_continuous : Continuous D.profit := D.profit_lipschitz.continuous

variable {D} {s t : ℝ} {x y : L}

omit [CutOK L] in
theorem IsOpt.degree_eq (h : D.IsOpt t x) :
    D x = ↑(D.profit t + t * rk x) := by
  rw [← net_zero, D.net_shift 0 t, h, sub_zero, EReal.coe_add]

omit [CutOK L] in
theorem IsOpt.ne_bot (h : D.IsOpt t x) : D x ≠ ⊥ := by
  rw [h.degree_eq]
  exact EReal.coe_ne_bot _

theorem isOpt_iff : D.IsOpt t x ↔ ↑(D.profit t + t * rk x) ≤ D x := by
  refine ⟨fun h => h.degree_eq.ge, fun h => (D.net_le_profit t x).antisymm ?_⟩
  rw [net, sub_eq_add_neg]
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel_right]

theorem IsOpt.secant (h : D.IsOpt t x) (s : ℝ) :
    D.profit t + (t-s)*rk x ≤ D.profit s := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← h, ← net_shift]
  exact D.net_le_profit s x

theorem isClosed_isOpt [MetricSpace L] [RankMetric L] (D : Degree L) :
    IsClosed {p : ℝ × L | D.IsOpt p.1 p.2} := by
  simp only [isOpt_iff]
  have hc : Continuous (fun p : ℝ × L => (↑(D.profit p.1 + p.1 * rk p.2) : EReal)) :=
    continuous_coe_real_ereal.comp ((D.profit_continuous.comp continuous_fst).add
      (continuous_fst.mul (continuous_rk.comp continuous_snd)))
  exact D.upperSemicontinuous.IsClosed_hypograph.preimage (continuous_snd.prodMk hc)

/-- Intersecting with an optimizer improves the objective; also at any higher rate. -/
theorem IsOpt.inf_gain (h : D.IsOpt t x) (s : ℝ) (y : L) :
    D.net s y + ↑((s-t) * gap y x) ≤ D.net s (y ⊓ x) := by
  have hm := D.net_supermod t y x
  rw [h, add_comm (D.net t (y ⊔ x))] at hm
  have h0 := (EReal.addLECancellable_coe _).add_le_add_iff_right.mp
    (hm.trans (add_le_add le_rfl (D.net_le_profit ..)))
  rw [D.net_shift s t y, D.net_shift s t (y ⊓ x), add_assoc, ← EReal.coe_add, gap]
  exact add_le_add h0 (EReal.coe_le_coe_iff.mpr (le_of_eq (by ring)))

/-- Joining with an optimizer improves the objective; also at any lower rate. -/
theorem IsOpt.sup_gain (h : D.IsOpt t x) (s : ℝ) (y : L) :
    D.net s y + ↑((t-s) * gap x y) ≤ D.net s (y ⊔ x) := by
  have hm := D.net_supermod t y x
  rw [h] at hm
  have h0 := (EReal.addLECancellable_coe _).add_le_add_iff_right.mp
    (hm.trans (add_le_add le_rfl (D.net_le_profit ..)))
  rw [D.net_shift s t y, D.net_shift s t (y ⊔ x), add_assoc, ← EReal.coe_add,
    gap_eq, sup_comm x y]
  exact add_le_add h0 (EReal.coe_le_coe_iff.mpr (le_of_eq (by ring)))

/-- Nesting for strictly ordered rates. -/
theorem IsOpt.anti (hx : D.IsOpt s x) (hy : D.IsOpt t y) (h : s < t) : y ≤ x := by
  have h0 := (hx.inf_gain t y).trans (D.net_le_profit ..)
  rw [hy, ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_iff_nonpos_right] at h0
  exact gap_nonpos.mp (nonpos_of_mul_nonpos_right h0 (sub_pos.mpr h))

variable (D)

/-- Existence of HN flags. -/
theorem isHN : D.IsHN D.hn := by
  choose f hf using D.exists_isOpt
  have hm : Antitone f := by
    intro s t h
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (hf s).anti (hf t) h
  obtain ⟨C, hC⟩ := D.bounded
  have hc (t : ℝ) : D.profit t + t * rk (f t) ≤ C := by
    rw [← EReal.coe_le_coe_iff, ← (hf t).degree_eq]
    exact hC _
  have exists_gt_both (a b : ℝ) : ∃ t, a < t ∧ b < t := by
    obtain ⟨t,h⟩ := exists_gt (max a b)
    exact ⟨t, max_lt_iff.mp h⟩
  have hu : (⨆ t, f t) = ⊤ := by
    refine eq_of_le_of_rk_ge le_top (le_of_not_gt fun h => ?_)
    obtain ⟨t,ht,ht'⟩ := exists_gt_both
      ((C-D.total) / (rk (⊤ : L) - rk (⨆ t, f t))) (0:ℝ)
    have hr := mul_le_mul_of_nonneg_left (rk_mono (le_iSup f (-t))) ht'.le
    linarith [D.total_sub_le_profit (-t), hc (-t), (div_lt_iff₀ (sub_pos.mpr h)).mp ht]
  have hl : (⨅ t, f t) = ⊥ := by
    symm
    refine eq_of_le_of_rk_ge bot_le (le_of_not_gt fun h => ?_)
    rw [rk_bot] at h
    obtain ⟨t,ht,ht'⟩ := exists_gt_both (C / rk (⨅ t, f t)) (0:ℝ)
    have hr := mul_le_mul_of_nonneg_left (rk_mono (iInf_le f t)) ht'.le
    linarith [D.profit_nonneg t, hc t, (div_lt_iff₀ h).mp ht]
  apply isHN_of_exists
  refine ⟨Score.ofAntitone f hm hu hl, fun t => ?_⟩
  let := Ranked.metricSpace L
  exact D.isClosed_isOpt.mem_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds
      (Score.tendsto_nhdsLT_iInf hm t)) (.of_forall hf)

theorem opt_hn_ge (t : ℝ) : D.IsOpt t (D.hn.ge t) := D.isHN t

theorem opt_hn_gt (t : ℝ) : D.IsOpt t (D.hn.gt t) := by
  let := Ranked.metricSpace L
  exact D.isClosed_isOpt.mem_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds
      (D.hn.tendsto_ge_right t)) (.of_forall D.opt_hn_ge)

theorem net_hn_ge (t : ℝ) : D.net t (D.hn.ge t) = D.profit t := D.opt_hn_ge t

theorem net_hn_gt (t : ℝ) : D.net t (D.hn.gt t) = D.profit t := D.opt_hn_gt t

@[simp]
theorem hn_ge_ne_bot (t : ℝ) : D (D.hn.ge t) ≠ ⊥ := (D.opt_hn_ge t).ne_bot

@[simp]
theorem hn_gt_ne_bot (t : ℝ) : D (D.hn.gt t) ≠ ⊥ := (D.opt_hn_gt t).ne_bot

variable {D}

/-- The closed upper level is the greatest optimizer. -/
theorem IsOpt.le_hn_ge (h : D.IsOpt t x) : x ≤ D.hn.ge t := by
  rw [Score.ge_eq]
  exact le_iInf₂ fun s hs => (D.opt_hn_ge s).anti h hs

/-- The strict upper level is the least optimizer. -/
theorem IsOpt.hn_gt_le (h : D.IsOpt t x) : D.hn.gt t ≤ x :=
  iSup₂_le fun s hs => h.anti (D.opt_hn_ge s) hs

theorem IsHN.eq {F} (h : D.IsHN F) : F = D.hn := by
  have h' (t) : D.IsOpt t (F.ge t) := h t
  ext t
  refine (h' t).le_hn_ge.antisymm ?_
  rw [F.ge_eq]
  exact le_iInf₂ fun s hs => (h' s).anti (D.opt_hn_ge t) hs

theorem eq_hn_of_gt {F : Score L} (h : ∀ t, D.IsOpt t (F.gt t)) : F = D.hn := by
  apply Score.ext_gt
  intro t
  refine le_antisymm ?_ (h t).hn_gt_le
  rw [F.gt_eq]
  exact iSup₂_le fun s hs => (D.opt_hn_gt t).anti (h s) hs

variable (D)

theorem tendsto_profit_atTop : Tendsto D.profit atTop (𝓝 0) := by
  let := Ranked.metricSpace L
  apply tendsto_order.2
  constructor
  · exact fun _ hb => .of_forall fun t => hb.trans_le (D.profit_nonneg t)
  intro b hb
  have hb' : D ⊥ < ↑b := by simpa
  filter_upwards [eventually_ge_atTop 0,
    D.hn.tendsto_ge_atTop.eventually (D.usc ⊥ _ hb')] with t ht h
  rw [(D.opt_hn_ge t).degree_eq, EReal.coe_lt_coe_iff] at h
  exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg ht (rk_nonneg _))) h

theorem tendsto_profit_atBot :
    Tendsto (fun t => D.profit t + t * rk (⊤ : L)) atBot (𝓝 D.total) := by
  let := Ranked.metricSpace L
  apply tendsto_order.2
  constructor
  · exact fun _ hb => .of_forall fun t => hb.trans_le (sub_le_iff_le_add.mp (D.total_sub_le_profit t))
  intro b hb
  have hb' : D ⊤ < ↑b := by rwa [← coe_total, EReal.coe_lt_coe_iff]
  filter_upwards [eventually_le_atBot 0,
    D.hn.tendsto_ge_atBot.eventually (D.usc ⊤ _ hb')] with t ht h
  rw [(D.opt_hn_ge t).degree_eq, EReal.coe_lt_coe_iff] at h
  exact lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonpos_left (rk_mono le_top) ht)) h

end OAI.NumberTheory.Langlands.Degree
