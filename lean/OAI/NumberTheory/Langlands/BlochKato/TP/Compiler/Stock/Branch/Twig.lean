module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench.Issue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.BranchCost

/-!
# Quantities in the binomial tree

Interval diameter m. Charge for degree: m times operand charge,
plus per-level overhead twice pulse denominator P.
Bonus: m minus level, allowing one dropped per split.
Spend per level proportional to number of leaves times H.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
open Binomial

namespace Branch

variable {g : Speed} (b : Branch g.n)

def ask (F : ℝ) : ℝ := b.m * F + (b.s+1)*(2*g.P)

def bonus : ℝ := b.m - (b.s:ℝ)

/-- Budget for the two ratio rows and the fork, plus children. -/
def budget : ℝ := (b.s+1)*(32*g.H)*(b.m+1)

/-- Split parameter; omitted fraction 1/(m+1). -/
def cuts : ℕ := 2 * b.m

lemma s_m : b.s ≤ b.m := by
  have := Nat.lt_two_pow_self (n := b.s)
  have := b.size
  omega

lemma ask_nonneg {F : ℝ} (hF : 0 ≤ F) : 0 ≤ b.ask F := by
  unfold ask; positivity

lemma bonus_nonneg : 0 ≤ b.bonus :=
  sub_nonneg.mpr (Nat.cast_le.mpr b.s_m)

lemma cuts_pos (h : b.s ≠ 0) : 1 ≤ b.cuts := by
  have := b.s_m; unfold cuts; omega

lemma gap_cuts : (gap b.cuts : ℝ) * (b.m+1) = 1 := by
  unfold gap cuts
  push_cast
  rw [div_mul_eq_mul_div, mul_add, mul_one, div_self (by positivity)]

lemma cuts_dvd : b.cuts + 2 ∣ 2*g.N := by
  have : 2 ^ b.s ≤ 2 ^ g.s := by
    rw [← b.size, ← g.n_size]; exact Nat.add_le_add_right b.m_le _
  have hs : b.s ≤ g.s := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  rw [show b.cuts + 2 = 2*(b.m+1) by unfold cuts;omega, b.size]
  exact mul_dvd_mul_left _ (pow_dvd_pow _ hs)

lemma kid_ask (h : b.s ≠ 0) (r) (F : ℝ) :
    (b.kid h r).ask F + b.half*F + g.P = b.ask F - g.P := by
  rw [ask,ask, add_right_comm _ (_ * (2*_)), ← add_mul, ← Nat.cast_add,b.kid_m,
    ← b.kid_s h r,Nat.cast_add,Nat.cast_one]
  ring

lemma kid_bonus (h : b.s ≠ 0) (r) :
    (b.kid h r).bonus + b.half = b.bonus + 1 := by
  rw [bonus,bonus, ← b.kid_s h r, ← b.kid_m h r,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  ring

lemma kids_budget (h : b.s ≠ 0) :
    (b.kid h false).budget + (b.kid h true).budget +
      32*g.H*(b.m+1) = b.budget := by
  have hm (r) : (b.kid h r).m+1 = b.half := Nat.sub_add_cancel b.half_pos
  have child (r) : (b.kid h r).budget = b.s*(32*g.H)*b.half := by
    rw [budget, ← b.kid_s h r, ← hm r]
    push_cast
    rfl
  have hh : (b.half:ℝ)+b.half = b.m+1 := by exact_mod_cast b.half_half h
  rw [child, child, ← mul_add, hh, budget]
  ring

lemma ask_high {F : ℝ} (hF : 0 ≤ F) : g.P ≤ b.ask F := by
  unfold ask
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hF))
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (Nat.cast_nonneg _)
  linarith only [Nat.cast_nonneg (α := ℝ) b.s]

lemma ask_room (F : ℝ) :
    (g.pulse:ℝ)*(b.ask F - g.P) + 1 ≤ (g.pulse:ℝ)*b.ask F := by
  rw [mul_sub,g.pulse_eq,div_mul_cancel₀ _ g.P_pos'.ne',sub_add_cancel]

lemma bonus_room : b.bonus ≤ (1-gap b.cuts) * (b.bonus + 1) := by
  rw [sub_mul, one_mul, le_sub_iff_add_le, add_le_add_iff_left]
  apply le_trans _ b.gap_cuts.le
  exact mul_le_mul_of_nonneg_left
    (add_le_add (sub_le_self _ (Nat.cast_nonneg _)) le_rfl)
    (Rat.cast_nonneg.mpr (gap_pos _).le)

variable {ι R : Type} [CommRing R] (B : Bench g ι R)

lemma match_share (i : Fin (b.cuts+1)) :
    (∃ k, B.Match (g.pulse * front i) k) ∧
      (∃ k, B.Match (g.pulse * back i) k) := by
  obtain ⟨k,hk⟩ := B.match_div ((mul_dvd_mul_left _ b.cuts_dvd).trans B.frame.pulse)
  push_cast at hk
  have hei (j : ℕ) : g.pulse * (j/(b.cuts+2):ℚ) =
      j * (1 / (g.P * (b.cuts + 2)):ℚ) := by
    rw [Speed.pulse,div_mul_div_comm,mul_one_div,one_mul]
  rw [front,back,← Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt),hei,hei]
  exact ⟨⟨_,hk.mul _⟩,⟨_,hk.mul _⟩⟩

end Branch
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
