module
public import OAI.NumberTheory.EllipticRank.Scale
public import OAI.NumberTheory.EllipticRank.Oracle.Spec
import all OAI.NumberTheory.RankCircuits.ScaleSeq

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth

variable {x y : ℝˢ}

/-- Taking one log preserves Archimedean equivalence. -/
private lemma step (_ : x ≼ hexp y) (_ : hexp y ≼ x) (_ : 0 < x)
    (_ : 0 < y) (_ : 1 ≺ y) :
    hlog x ≼ y ∧ y ≼ hlog x ∧ 0 < hlog x := by
  have pos : 0 < hexp y := by standardize; exact Real.exp_pos _
  have big := hexp_fast y ‹_› ‹_›
  have l : hexp y ≤ x ^2 := by trop
  have r : x ≤ (hexp y)^2 := by trop
  have a : y ≤ 2 * hlog x := by
    standardize with l pos
    simpa using Real.log_le_log pos l
  have p : 0 < x := by trop
  have b : hlog x ≤ 2 * y := by
    standardize with r p
    simpa using Real.log_le_log p r
  trop

lemma log_horizon : hlog horizonH ≼ logHorizonCore ∧
    logHorizonCore ≼ hlog horizonH ∧ 0 < hlog horizonH := by
  have p := logHorizonCore_pos
  have t := Slack_horizon_gap (show 0 < 1 from by decide)
  have pp : 0 < hexp logHorizonCore := by standardize; exact Real.exp_pos _
  have b := hexp_fast _ p (by trop)
  apply step <;> trop [horizonH_bounds]



lemma log2_horizon :
    hlog (hlog horizonH) ≼ (Qbits 510000000 : ℝˢ) ∧
    (Qbits 510000000 : ℝˢ) ≼ hlog (hlog horizonH) ∧
    0 < hlog (hlog horizonH) := by
  have h := log_horizon
  unfold logHorizonCore at h
  trop [step h.1 h.2.1 h.2.2 (by trop) (by trop)]

lemma log3_horizon :
    (idx : ℝˢ) ≼ hlog (hlog (hlog horizonH)) ∧
    hlog (hlog (hlog horizonH)) ≼ₐ[(idx : ℝˢ)] 1 ∧
    0 < hlog (hlog (hlog horizonH)) := by
  have h := log2_horizon
  rw [←X_exp] at h
  have := X_est 510000000
  trop [hlog_two,step h.1 h.2.1 h.2.2 (by trop [hlog_two]) (by trop [hlog_two])]

private lemma slow (hx : 1 < x) (_ : x ≼ₐ[(idx : ℝˢ)] 1) : 0 < hlog x ∧ hlog x ≺ (idx : ℝˢ) := by
  have p : 0 < hlog x := by standardize with hx; exact Real.log_pos hx
  have e : hexp (hlog x) = x := by standardize with hx; exact Real.exp_log (by linarith)
  refine ⟨p, fun h => ?_⟩
  trop [hexp_fast _ p (by trop)]


open Oracle

lemma slack_precision : 1 ≺ₐ[Slack 1] precision := by
  let l := hlog (hlog horizonH)
  have f := log2_horizon
  change l ≼ _ ∧ _ ≼ l ∧ 0 < l at f
  have m := log3_horizon
  change _ ≼ hlog l ∧ hlog l ≼ₐ[_] 1 ∧ 0 < hlog l at m
  have s := slow (by trop) m.2.1
  have pos : 0 < hexp (l / hlog (hlog l)) := by standardize; exact Real.exp_pos _
  have g : 1 ≺ₐ[Slack 1] hexp (l / hlog (hlog l)) := by
    rw [← exp_ln_Slack]
    apply hexp_gap
    · rw [exp_ln_Slack]; trop
    · trop
    · trop
  change 1 ≺ₐ[Slack 1] max 2 (hexp (l / hlog (hlog l)))
  trop

lemma low_slack {j} (h : 0 < j) : Oracle.Low (SlackS j) := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ j from h) with rfl|k
  · trop [slack_precision]
  · trop [Slack_gap k,slack_precision]


lemma cloud_thin : Oracle.Thin (Cloud 1) := by
  have : 2 ≤ precision := le_max_left ..
  apply hexp_gap
  · change 2 ≤ Cloud 1; trop
  · trop
  · trop [slack_precision]
