module

public import OAI.NumberTheory.Langlands.Degree.Pay
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Lower optimizer path

Convenience API for the lower optimizer `D.botOpt ⊥ b`
as a function of support slope parameter and domain cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable (D : Degree L) {a b c x y : L}

open Filter
open scoped Topology RankMetric

/-- Strict-threshold optimizer. -/
def course (b : L) (t : ℝ) : L := D.botOpt ⊥ b t

variable [CutOK L]

theorem course_opts (b : L) (t : ℝ) :
    D.course b t ∈ D.opts ⊥ b t :=
  D.botOpt_mem bot_le _

theorem course_le (b : L) (t : ℝ) :
    D.course b t ≤ b := (D.course_opts b t).1.2

theorem course_reward (b : L) (t : ℝ) :
    D.reward t (D.course b t) = D.capacity b t :=
  (D.course_opts b t).2.trans (D.optVal_bot ..)

theorem course_paid (b : L) (t : ℝ) : D.Paid (D.course b t) := by
  rw [Paid, ne_eq, ← D.reward_eq_bot (v := t), D.course_reward]
  exact EReal.coe_ne_bot _

theorem gain_course (b : L) (t : ℝ) :
    D.gain t (D.course b t) = D.capacity b t := by
  rw [← EReal.coe_eq_coe_iff, D.coe_gain t (D.course_paid b t), course_reward]

theorem course_le_cap (t : ℝ) (hx : D.Paid x) (hxb : x ≤ b)
    (h : D.capacity b t ≤ D.gain t x) :
    D.course b t ≤ x := by
  apply D.botOpt_le
  exact ⟨⟨bot_le, hxb⟩, by
    rw [optVal_bot, ← D.coe_gain t hx, le_antisymm (D.gain_le_capacity t hx hxb) h]⟩

theorem course_upside (b : L) (t : ℝ) :
    D.upside (D.course b t) b t ≤ 0 := by
  apply D.upside_le (D.course_paid b t) (D.course_le b t)
  intro x hx _ hxb
  rw [gain_course, sub_nonpos]
  exact D.gain_le_capacity t hx hxb

theorem course_downside (b : L) (t : ℝ) :
    D.downside ⊥ (D.course b t) t ≤ 0 := by
  apply D.downside_le (D.course_paid b t) bot_le
  intro x hx _ hx'
  rw [gain_course, sub_nonpos]
  exact D.gain_le_capacity t hx (hx'.trans (D.course_le b t))

theorem course_le_ceiling (t : ℝ) (hx : D.Paid x)
    (hxy : x ≤ y) (hby : b ≤ y) (h : D.upside x y t ≤ 0) :
    D.course b t ≤ x := by
  have hw := D.course_paid b t
  have hwb := D.course_le b t
  refine le_trans (D.course_le_cap t (hw.inf hx) (inf_le_left.trans hwb) ?_) inf_le_right
  linarith only [D.gain_course b t, D.gain_sup_inf t hw hx, h,
    D.le_upside t (hw.sup hx) le_sup_right (sup_le (hwb.trans hby) hxy)]

theorem course_mono (h : a ≤ b) (t : ℝ) :
    D.course a t ≤ D.course b t :=
  D.course_le_ceiling t (D.course_paid b t) (D.course_le b t) h (D.course_upside b t)

theorem floor_le_course {s t : ℝ} (hx : D.Paid x) (hxb : x ≤ b) (hst : s < t)
    (h : D.downside ⊥ x s ≤ 0) :
    x ≤ D.course b t := by
  have hw := D.course_paid b t
  have h₁ : D.gain s (D.course b t) ≤ D.gain s (D.course b t ⊔ x) := by
    linarith only [D.gain_sup_le s hw hx, h]
  have h₂ := D.gain_le_capacity t (hw.sup hx) (sup_le (D.course_le b t) hxb)
  rw [← D.gain_course, D.gain_shift t s, D.gain_shift t s] at h₂
  apply gap_nonpos.mp
  rw [gap_eq, sup_comm, sub_nonpos]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hst)
  linarith only [h₁, h₂]

theorem course_monotone (b : L) : Monotone (D.course b) :=
  monotone_iff_forall_lt.mpr fun _ _ h =>
    D.le_of_opts (D.course_opts _ _) D.paid_bot (D.course_opts _ _) le_rfl h

theorem course_rk_monotone (b : L) : Monotone (fun t => rk (D.course b t)) :=
  fun _ _ h => rk_mono (D.course_monotone b h)

theorem course_secant (b : L) (s t : ℝ) :
    (t - s) * rk (D.course b s) ≤ D.capacity b t - D.capacity b s := by
  have h := D.gain_le_capacity t (D.course_paid b s) (D.course_le b s)
  rw [D.gain_shift t s, D.gain_course] at h
  linarith only [h]

theorem tendsto_course [MetricSpace L] [RankMetric L] (b : L) (t : ℝ) :
    Tendsto (D.course b) (𝓝[<] t) (𝓝 (D.course b t)) := by
  obtain ⟨g, hm, hl, hg⟩ := exists_seq_strictMono_tendsto t
  have h : Tendsto (fun n => D.course b (g n)) atTop (𝓝 (D.course b t)) :=
    D.tendsto_botOpt D.paid_bot bot_le hm hl hg (fun _ => D.course_opts _ _)
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε he
  obtain ⟨n, hn⟩ := (h ε he).exists
  filter_upwards [Ioo_mem_nhdsLT (hl n)] with s hs
  rw [dist_eq_rdist, rdist_of_le (D.course_monotone b hs.2.le)]
  rw [dist_eq_rdist, rdist_of_le (D.course_monotone b (hl n).le)] at hn
  exact (sub_le_sub le_rfl (D.course_rk_monotone b hs.1.le)).trans_lt hn

theorem tendsto_course_rk (b : L) (t : ℝ) :
    Tendsto (fun s => rk (D.course b s)) (𝓝[<] t) (𝓝 (rk (D.course b t))) := by
  let := Ranked.metricSpace L
  exact (continuous_rk.tendsto _).comp (D.tendsto_course _ _)

end OAI.NumberTheory.Langlands.Degree
