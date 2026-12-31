module

public import OAI.Geometry.Langlands.EF.Currency.Pattern
import OAI.Geometry.Langlands.EF.FS.FastSum
import Mathlib.Tactic.Ring

/-!
# Fee and width accounting for amplification

Packet rows fit linear budgets. After many rows, round the aggregate
widths `z` to a bin, leaving padding for metadata.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

variable {V D J : Type}

namespace Pattern

variable (p : Pattern V D J)

def fees : ℝ := ∑ᶠ i, p.fee i

def base : ℝ := p.budget + 2 * p.fees

/-- Budgets before metadata padding. -/
structure Fit (U : ℕ) (ε : ℝ) (n : ℕ) (o : Obar.Pair) (z : Links V J → ℕ) : Prop where
  width (e) : z e ≤ n * U
  coins : ∑ᶠ j, z (.inl j) ≤ n * p.cash
  charge : p.charge z ≤ n * p.base + ε * level o

section

variable [Finite V]

lemma fees_nonneg : 0 ≤ p.fees := by
  simpa [fees] using FS.sum_le (fun i => (p.pos i).le)

lemma base_nonneg : 0 ≤ p.base :=
  add_nonneg p.nonneg (mul_nonneg zero_le_two p.fees_nonneg)

lemma charge_sum {ι : Type} [Finite ι] (z : ι → Links V J → ℕ) :
    p.charge (fun e => ∑ᶠ i, z i e) = ∑ᶠ i, p.charge (z i) := by
  simp only [charge, Nat.cast_finsum, FS.sum_mul]
  exact FS.sum_comm _

lemma charge_le {z : Links V J → ℕ} {b : ℕ} (h : ∀ i, z (.inr i) ≤ b) :
    p.charge z ≤ b * p.fees := by
  rw [fees, FS.mul_sum]
  exact FS.sum_le fun i =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (p.pos i).le

lemma charge_le_add {y z : Links V J → ℕ} {b : ℕ}
    (h : ∀ i, z (.inr i) ≤ y (.inr i) + b) :
    p.charge z ≤ p.charge y + b * p.fees := by
  rw [charge, charge, fees, FS.mul_sum, ← FS.sum_add]
  apply FS.sum_le
  intro i
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (p.pos i).le

lemma fit_zero (U : ℕ) (ε : ℝ) (n : ℕ) :
    p.Fit U ε n 0 (fun _ => 0) where
  width _ := Nat.zero_le _
  coins := by simp
  charge := by
    simpa [charge, level] using mul_nonneg (Nat.cast_nonneg n) p.base_nonneg

end

variable {p} {U n : ℕ} {ε : ℝ}

lemma Fit.sum [Finite V] [Finite J] {r : ℕ} {o : Fin r → Obar.Pair}
    {z : Fin r → Links V J → ℕ} (h : ∀ i, p.Fit U ε n (o i) (z i)) :
    p.Fit U ε (r*n) (∑ᶠ i, o i) (fun e => ∑ᶠ i, z i e) where
  width e := (FS.sum_le (fun i => (h i).width e)).trans (by
    rw [FS.sum_const, Nat.card_fin, smul_eq_mul, mul_assoc])
  coins := by
    rw [FS.sum_comm]
    exact (FS.sum_le (fun i => (h i).coins)).trans (by
      rw [FS.sum_const, Nat.card_fin, smul_eq_mul, mul_assoc])
  charge := by
    rw [charge_sum]
    refine (FS.sum_le (fun i => (h i).charge)).trans (le_of_eq ?_)
    simp only [level, FS.fst_sum, FS.snd_sum, ← FS.sum_add, Nat.cast_finsum]
    rw [FS.sum_add, FS.sum_const, Nat.card_fin, nsmul_eq_mul, Nat.cast_mul, FS.mul_sum, mul_assoc]

variable {o : Obar.Pair} {z : Links V J → ℕ}

/-- Rounded bin for a fitting profile. -/
def Fit.round [Finite J] (h : p.Fit U ε n o z) (hn : 0 < n) : p.Bin U where
  widths e := z e / n + 2
  positive _ := Nat.succ_pos _
  le e := Nat.add_le_add_right (Nat.div_le_of_le_mul (h.width e)) _
  coin_cap := by
    rw [FS.sum_add, FS.sum_const, smul_eq_mul, mul_comm, cap]
    apply Nat.add_le_add_right
    refine Nat.le_of_mul_le_mul_left ?_ hn
    rw [FS.mul_sum]
    exact (FS.sum_le (fun _ => Nat.mul_div_le ..)).trans h.coins

lemma Fit.rounded_charge [Finite V] (h : p.Fit U ε n o z) (b : p.Bin U)
    (hb : ∀ e, b.widths e = z e / n + 2) :
    p.charge (scale n b.widths) ≤ n*p.fund + ε*level o := by
  have bound (e) : scale n b.widths e ≤ z e + n*2 := by
    rw [scale, hb, mul_add]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  refine (p.charge_le_add (fun _ => bound _)).trans ?_
  refine (add_le_add (h.charge) (le_refl _)).trans (le_of_eq ?_)
  rw [base, fund, fees, Nat.cast_mul, Nat.cast_ofNat]
  ring

end Pattern

end OAI.Geometry.Langlands.EF.Currency
