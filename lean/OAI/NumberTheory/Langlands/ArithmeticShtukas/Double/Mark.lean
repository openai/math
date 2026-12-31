module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Day
import OAI.NumberTheory.Langlands.Wires.RunningPeriod
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! # Spans after a whisker

The kernels, push and excess terms in a Span use only rank data.
Whiskering therefore scales everything by the spectator rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Mark
open Diagonal
open scoped Ac

variable (D : Cloud) (t d : ℝ) (X : D.N)
    {Y Z U V : D.N}

local notation "ℓ" => len D.C
local notation "r" => D.W.rank
local notation "c" f:max => D.W.coeff f t
local notation "w" f:max => D.W.coeff (D.R.active.wl X f) t

theorem len_mark (h : 0 ≤ d) (h' : d ≤ t) :
    (len D.C).sb (Depths.D (t-d) (D.W.eval t X)) = d * D.W.rank X := by
  rw [Length.sb_D, D.W.len_eval, D.W.h_eval, min_eq_left (by linarith),
    max_eq_left (h.trans h'), max_eq_left (sub_nonneg.mpr h')]
  ring

private theorem le_ker {A B : D.C} (f : Mor A B) (S : Sb A) :
    S ≤ f.ker ↔ (ℓ).sb (f.push S) = 0 := by
  rw [(len_faithful D.C).sb_eq_zero, ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot]

private theorem tensor_len :
    ℓ (D.W.eval t (X ⊗ₒ Y)) = r X * ℓ (D.W.eval t Y) := by
  rw [D.W.len_eval,D.W.len_eval,D.R.rank_tensor]
  ring

variable (f : D.W.Mat Y Z) (g : D.W.Mat Y U)

private theorem rank_eq :
    (ℓ).rk (w f) = r X * (ℓ).rk (c f) :=
  D.R.crk_wl ..

private theorem push_eq (a : D.W.Mat V Y) :
    (ℓ).sb ((w f).push (w a).range) =
      r X * (ℓ).sb ((c f).push (c a).range) := by
  rw [← Mor.range_seq, ← D.W.coeff_seq, ← D.R.active.wl_seq,
    ← Mor.range_seq, ← D.W.coeff_seq]
  exact rank_eq ..

private theorem ker_eq :
    (ℓ).sb (w f).ker = r X * (ℓ).sb (c f).ker := by
  rw [← add_left_inj ((ℓ).rk (w f)), Length.ker_add_rk, tensor_len, rank_eq,
    ← mul_add, Length.ker_add_rk]

private theorem push_ker :
    (ℓ).sb ((w g).push (w f).ker) =
      r X * (ℓ).sb ((c g).push (c f).ker) := by
  obtain ⟨a,ha⟩ := D.W.column (c f).ker
  have wa : (w a).range = (w f).ker := by
    refine (len_faithful D.C).sb_eq ((le_ker ..).mpr ?_) ?_
    · rw [push_eq, ha, (le_ker ..).mp le_rfl, mul_zero]
    · rw [ker_eq, ← ha]
      exact rank_eq ..
  rw [← wa, push_eq, ha]

private theorem le (h : (c f).ker ≤ (c g).ker) :
    (w f).ker ≤ (w g).ker := by
  rw [le_ker, push_ker, (le_ker ..).mp h, mul_zero]

theorem bot (h : (c f).ker = ⊥) : (w f).ker = ⊥ := by
  rw [← (len_faithful D.C).sb_eq_zero, ker_eq, h, Length.sb_bot, mul_zero]

theorem top (h : (c f).ker = ⊤) : (w f).ker = ⊤ := by
  refine (len_faithful D.C).sb_eq le_top ?_
  rw [ker_eq, h, Length.sb_top, Length.sb_top, tensor_len]

theorem inf (p : D.W.Mat Y V)
    (h : (c f).ker ⊓ (c p).ker = (c g).ker) :
    (w f).ker ⊓ (w p).ker = (w g).ker := by
  refine ((len_faithful D.C).sb_eq (le_inf
    (le _ _ _ _ _ (h ▸ inf_le_left))
    (le _ _ _ _ _ (h ▸ inf_le_right))) ?_).symm
  rw [ker_eq, ← h, ← add_right_inj ((ℓ).sb ((w p).push (w f).ker)),
    Length.sb_push_add, push_ker, ← mul_add, Length.sb_push_add, ker_eq]

theorem excess :
    (ℓ).sb ((w g).push (w f).ker) -
      (ℓ).sb ((w g).push (w f).ker ⊓ Depths.D (t-d) _) =
    r X * ((ℓ).sb ((c g).push (c f).ker) -
      (ℓ).sb ((c g).push (c f).ker ⊓ Depths.D (t-d) _)) := by
  obtain ⟨p,h⟩ := D.W.exists_period U d
  rw [← D.W.K_eval, ← D.W.K_eval, ← h.ker, ← (h.wl D.R X).ker]
  have aux {A B : D.C} (S : Sb A) (a : Mor A B) :
      (ℓ).sb S - (ℓ).sb (S ⊓ a.ker) = (ℓ).sb (a.push S) :=
    (eq_sub_of_add_eq ((ℓ).sb_push_add a S)).symm
  rw [aux, aux, ← Mor.seq_push, ← D.W.coeff_seq, ← D.R.active.wl_seq,
    ← Mor.seq_push, ← D.W.coeff_seq]
  exact push_ker ..

theorem range_wr (hd : 0 ≤ d) (hd' : d ≤ t)
    (h : (c f).range = Depths.D (t-d) _) :
    (c (D.R.active.wr f X)).range = Depths.D (t-d) _ := by
  have a (u : D.W.Mat Y Z) :
      (ℓ).sb (c (D.R.active.wr u X)).range = (ℓ).sb (c u).range * r X :=
    D.R.crk_wr ..
  apply (len_faithful D.C).sb_eq
  · obtain ⟨p,k⟩ := D.W.exists_period Z d
    rw [← D.W.K_eval, ← k.ker] at h
    rw [← D.W.K_eval, ← (k.wr D.R X).ker, le_ker, ← Mor.range_seq, ← D.W.coeff_seq,
      ← D.R.active.wr_seq, a, D.W.coeff_seq, Mor.range_seq, h, (le_ker ..).mp le_rfl, zero_mul]
  · rw [a,h,len_mark D t d _ hd hd',len_mark D t d _ hd hd',
      D.R.rank_tensor,mul_assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Mark
