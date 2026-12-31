module

public import OAI.NumberTheory.Langlands.LocalSat
public import OAI.NumberTheory.Langlands.LengthRanked
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import OAI.NumberTheory.Langlands.Length.WinLength

/-!
# Divisible part on a ray

Paper 1, calculus:divisible. We use ordinary lengths directly; no profile bound
needed. If the lengths on prefixes are p(t), then projecting from width s+t to t
gives length p(s+t)−p(s). The limits of these increments are additive. They are
the lengths on the divisible part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter

variable {C : Ac} [Abel C] [Tau C] {B : FB C}

private theorem tau_closed {X : C} (S : Sb X) {x} (hx : x ∈ S) (t : ℝ) : tau t X x ∈ S := by
  obtain ⟨x,rfl⟩ := Sb.mem_iff.mp hx
  rw [← Mor.seq_apply,← tau_nat,Mor.seq_apply]
  exact S.incl_mem _

theorem Length.split_win (ℓ : Length C ℝ) {a b d : ℝ} (ha : a ≤ d) (hb : b ≤ d)
    (e : a + b = d) (S : Sb (win d B)) :
    ℓ.sb ((down B ha).push S) + ℓ.sb ((up B hb).pull S) = ℓ.sb S := by
  have eqn : (down B ha).ker = (up B hb).range := by
    rw [← (exact_tau_down B ha).range, show tau a _ = down B hb ≫ₐ up B hb by
      rw [down_up,show d - b = a by linarith], (epic_down B hb).range_seq]
  rw [← ℓ.sb_push_monic (monic_up B hb),Mor.push_pull,← eqn,ℓ.sb_push_add]

theorem Saturated.sb_eq {Q : ∀ d, Sb (win d B)} (h : Saturated Q)
    (ℓ : Length C ℝ) (d : ℝ) :
    ℓ.sb (Q d) = max d 0 * ℓ.sb (Q 1) :=
  ℓ.win_eq h.obj d

structure RaySub (B : FB C) where
  sub : ∀ d, Sb (win d B)
  prefix_eq : ∀ {d m : ℝ} (h : d ≤ m), (up B h).pull (sub m) = sub d

namespace RaySub

variable (P : RaySub B) {a b d m : ℝ}

theorem push_down_le (h : a ≤ b) : (down B h).push (P.sub b) ≤ P.sub a := by
  rw [← P.prefix_eq h]
  rintro _ ⟨x,hx,rfl⟩
  rw [Mor.mem_pull,← Mor.seq_apply,down_up]
  exact tau_closed _ hx _

theorem mono_sb (ℓ : Length C ℝ) : Monotone (fun d ↦ ℓ.sb (P.sub d)) := by
  intro a b e
  dsimp only
  rw [← P.prefix_eq e,← ℓ.sb_push_monic (monic_up B e),Mor.push_pull]
  exact ℓ.sb_mono inf_le_left

def stage (d m : ℝ) : Sb (win d B) :=
  if h : d ≤ m then (down B h).push (P.sub m) else P.sub d

theorem stage_le (d m : ℝ) : P.stage d m ≤ P.sub d := by
  unfold stage
  split
  · exact P.push_down_le _
  · exact le_rfl

theorem anti (d : ℝ) : Antitone (P.stage d) := by
  intro m n e
  by_cases h : d ≤ m
  · rw [stage,dite_eq_left (h.trans e),stage,dite_eq_left h,← down_trans B h e, Mor.seq_push]
    exact Mor.push_mono _ (P.push_down_le _)
  · exact (P.stage_le _ _).trans_eq (by rw [stage,dite_eq_right h])

variable [Measured C] [LengthComplete C]

/-- The largest divisible, equivalently saturated, part. -/
def divisible (d : ℝ) : Sb (win d B) := ⨅ m, P.stage d m

theorem divisible_le (d : ℝ) : P.divisible d ≤ P.sub d :=
  iInf_le_of_le d (P.stage_le d d)

theorem le_divisible {Q : ∀ d, Sb (win d B)}
    (h : Saturated Q) (hq : Q ≤ P.sub) : Q ≤ P.divisible := by
  intro d
  refine le_iInf fun m => ?_
  unfold stage
  split
  · rw [← h.push_down (d := d) ‹d ≤ m›]
    exact Mor.push_mono _ (hq m)
  exact hq d

attribute [local instance] RankMetric.infConvergenceClass

theorem tendsto_stage (d : ℝ) : Tendsto (P.stage d) atTop (𝓝 (P.divisible d)) :=
  tendsto_atTop_iInf (P.anti _)

theorem push_divisible (e : a ≤ b) :
    (down B e).push (P.divisible b) = P.divisible a := by
  refine tendsto_nhds_unique ?_ (P.tendsto_stage a)
  refine ((down B e).continuous_push.continuousAt.tendsto.comp (P.tendsto_stage b)).congr' ?_
  filter_upwards [eventually_ge_atTop b] with m hm
  rw [Function.comp_apply,stage,dite_eq_left hm,← Mor.seq_push,down_trans,stage,dite_eq_left (e.trans hm)]

theorem increment (ha : 0 ≤ a) :
    Tendsto (fun m ↦ rk (P.sub (a+m)) - rk (P.sub m)) atTop (𝓝 (rk (P.divisible a))) := by
  refine ((continuous_rk.continuousAt.tendsto.comp (P.tendsto_stage a)).comp
    (tendsto_atTop_add_const_left _ a tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m hm
  have ham : a ≤ a + m := by linarith
  change rk (P.stage a (a+m)) = _
  rw [eq_sub_iff_add_eq,stage,dite_eq_left ham,← P.prefix_eq (show m ≤ a + m by linarith)]
  exact (len C).split_win _ _ rfl _

theorem add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rk (P.divisible a) + rk (P.divisible b) = rk (P.divisible (a+b)) := by
  refine tendsto_nhds_unique ?_ (P.increment (add_nonneg ha hb))
  refine (((P.increment ha).comp (tendsto_atTop_add_const_left _ b tendsto_id)).add
    (P.increment hb)).congr fun m => ?_
  rw [add_assoc]
  exact sub_add_sub_cancel _ _ _

theorem saturated : Saturated P.divisible where
  push_down e := P.push_divisible e
  pull_up {a b} e := by
    have hle : P.divisible a ≤ (up B e).pull (P.divisible b) := by
      rw [← P.push_divisible e]
      rintro _ ⟨x,hx,rfl⟩
      rw [Mor.mem_pull,← Mor.seq_apply,down_up]
      exact tau_closed _ hx _
    refine eq_of_le_of_rk_ge hle ?_ |>.symm
    rcases le_total a 0 with ha|ha
    · refine ((len C).sb_le _).trans ?_
      rw [(len C).win_eq,max_eq_right ha,zero_mul]
      exact (len C).sb_nonneg _
    · have h := (len C).split_win (sub_le_self b ha) e (sub_add_cancel ..) (P.divisible b)
      rw [P.push_divisible] at h
      refine le_of_eq (add_left_cancel (h.trans ?_))
      have h' := (P.add (sub_nonneg.mpr e) ha).symm
      rw [sub_add_cancel] at h'
      exact h'

theorem tendsto_normalized :
    Tendsto (fun d ↦ rk (P.sub d) / d) atTop (𝓝 (rk (P.divisible 1))) := by
  let p := fun d ↦ rk (P.sub d)
  have p0 : p 0 = 0 := by
    refine le_antisymm (((len C).sb_le _).trans ?_) ((len C).sb_nonneg _)
    rw [(len C).win_eq,max_self,zero_mul]
  have td : Tendsto (fun n : ℕ => p ↑(n+1) - p n) atTop (𝓝 (rk (P.divisible 1))) := by
    refine ((P.increment zero_le_one).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    change p (1+(n:ℝ)) - _ = _
    rw [add_comm,Nat.cast_add,Nat.cast_one]
  have tn : Tendsto (fun n : ℕ => p n / n) atTop (𝓝 (rk (P.divisible 1))) := by
    refine td.cesaro.congr fun n => ?_
    rw [Finset.sum_range_sub (fun i : ℕ => p i),Nat.cast_zero,p0,sub_zero,div_eq_inv_mul]
  have tc := (tn.comp tendsto_nat_ceil_atTop).mul
    (tendsto_nat_ceil_div_atTop (R := ℝ))
  rw [mul_one] at tc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tc ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd
    rw [le_div_iff₀ hd, mul_comm]
    rw [Sb.rk_eq, ← max_eq_left hd.le,← P.saturated.sb_eq,max_eq_left hd.le]
    exact (len C).sb_mono (P.divisible_le d)
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have e : (0 : ℝ) < ⌈d⌉₊ := hd.trans_le (Nat.le_ceil d)
    rw [Function.comp_apply,← mul_div_assoc,div_mul_cancel₀ _ e.ne']
    exact div_le_div_of_nonneg_right (P.mono_sb _ (Nat.le_ceil d)) hd.le

end RaySub
end OAI.NumberTheory.Langlands
