module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Win
public import OAI.NumberTheory.Langlands.Degree.OptInterval

import OAI.NumberTheory.Langlands.RankedLimit

/-! Transfer Tips from Degree optimum. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft

open Filter
open scoped Topology

variable {L : Type*} [Lattice L] [Ranked L]
  {Q : Type*} [CompleteLattice Q] [Ranked Q]

/-- All cuts regular represented in smaller lattice. -/
structure Resembles (π : L → Q) (d : L → ℝ) (D : Degree Q) : Prop where
  le {a b} : π a ≤ π b ↔ a ≤ b
  rank (a) : rk (π a) = rk a
  on (a) : D (π a) = d a
  cover (x) : D x ≠ ⊥ → ∃ a, π a = x

namespace Resembles

variable {π : L → Q} {d : L → ℝ} {D : Degree Q}
  (h : Resembles π d D) (hd : Tariff d) {a b : L}
include h

theorem reward (t) (x) : D.reward (-t) (π x) = net d t x := by
  rw [Degree.reward, h.on, h.rank, ← EReal.coe_add, net, neg_mul, sub_eq_add_neg]

theorem fin (a) : D (π a) ≠ ⊥ := by simp [h.on]

variable [CutOK Q]
include hd

theorem achieves (hab : a ≤ b) (t : ℝ) :
    ∃ x, π x = D.topOpt (π a) (π b) (-t) ∧ a ≤ x ∧ x ≤ b ∧
      gain d t a x = win d a b t := by
  have p := h.le.mpr hab
  obtain ⟨⟨l,r⟩,e⟩ := D.topOpt_mem p (-t)
  obtain ⟨x,hx⟩ := h.cover (D.topOpt (π a) (π b) (-t)) fun hf =>
    D.optVal_ne_bot ⟨le_rfl,p⟩ (h.fin _) (-t) (by rw [← e, Degree.reward, hf, EReal.bot_add])
  rw [← hx, h.le] at l r
  refine ⟨x,hx,l,r,le_antisymm (hd.le_win l r _) (win_le hab fun y l r => gain_le_gain.mpr ?_)⟩
  rw [← EReal.coe_le_coe_iff, ← h.reward, ← h.reward, hx, e]
  exact D.reward_le_optVal ⟨h.le.mpr l,h.le.mpr r⟩ _

theorem tip [MetricSpace Q] [RankMetric Q] (hab : a ≤ b) (t) :
    ∃ x, Tip d a b t x := by
  obtain ⟨x,hx,l,r,e⟩ := h.achieves hd hab t
  refine ⟨x,l,r,e,?_⟩
  intro u hu
  obtain ⟨s,h₁,h₂,h₃⟩ := exists_seq_strictAnti_tendsto (-t)
  have p := h.le.mpr hab
  have H := D.tendsto_topOpt (h.fin _) p h₁ h₂ h₃ (fun n => D.topOpt_mem p _)
  rw [← h.rank x,hx]
  refine ge_of_tendsto' (((continuous_rk.tendsto _).comp H).sub_const _) ?_
  intro n
  obtain ⟨y,hy,y₁,y₂,ey⟩ := h.achieves hd hab (-s n)
  rw [neg_neg] at hy
  rw [Function.comp_apply, ← hy, h.rank]
  apply le_of_mul_le_mul_left _ (show 0 < t - -s n from by linarith [h₂ n])
  have hh := hd.le_win y₁ y₂ t
  unfold gain net at ey hh
  linarith [hu (-s n)]

theorem opt (hab : a ≤ b) (t : ℝ) :
    D.optVal (π a) (π b) (-t) = ↑(win d a b t + net d t a) := by
  obtain ⟨x,hx,_,_,e⟩ := h.achieves hd hab t
  rw [← (D.topOpt_mem (h.le.mpr hab) (-t)).2, ← hx, h.reward,
    ← e, gain, sub_add_cancel]
