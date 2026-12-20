module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Data
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

open Real
variable {S I : Type} {B : ℕ} {q : ℝ}

lemma log2 : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor <;> linarith [one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num),
    log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

lemma eps_pos (q) : 0 < eps q := exp_pos _

def slack (B : ℕ) (q : ℝ) := B / q^2

namespace Ready
variable (r : Ready S I B q)
include r

lemma pos : 0 < q := by linarith [r.big]
lemma many6 : q^6 ≤ B := (pow_le_pow_right₀ (by linarith [r.big]) (by decide)).trans r.many
lemma blocks : 1 ≤ (B:ℝ) := (one_le_pow₀ (by linarith [r.big])).trans r.many

lemma qs : q^2 ≤ slack B q := by
  unfold slack
  exact (le_div_iff₀ (pow_pos r.pos _)).mpr (by
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by linarith [r.big]) (by decide)).trans r.many)
lemma slack1 : 1 ≤ slack B q := (one_le_pow₀ (by linarith [r.big])).trans r.qs

lemma fine : 100*q*eps q ≤ exp (-q) := by
  rw [eps,exp_neg,← div_eq_mul_inv, div_le_iff₀ (exp_pos _), ← exp_add]
  exact le_trans (by cash [r.big]) (add_one_le_exp _)

lemma room :
    B * log (Nat.card S) + q^2 ≤ Nat.card I * log 2 := by
  have u : 2*q^2 ≤ √(B:ℝ) := by
    apply le_sqrt_of_sq_le
    exact le_trans (by cash [r.big]) r.many6
  calc
    _ ≤ B * log (Nat.card S) + √(B:ℝ) * log 2 := by cash only [u,log2]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right r.bits (show 0 ≤ log 2 by linarith [log2])
      rwa [add_mul, mul_assoc, div_mul_cancel₀ _ (show log 2 ≠ 0 by linarith [log2])] at h

lemma space : B * log (Nat.card S) ≤ Nat.card I * log 2 := by
  linarith [r.room,sq_nonneg q]

/-- Convert small exponent overhead (within replica) to weight. -/
lemma loss {x y : ℝ} (h : x ≤ B*y + 4*slack B q) : x/B ≤ y + 4/q^2 := by
  apply (div_le_iff₀ (show 0 < (B:ℝ) by linarith [r.blocks])).mpr
  exact h.trans (by unfold slack; apply le_of_eq; ring)

lemma loss' {x y : ℝ} (h : B*y ≤ x + 4*slack B q) : y ≤ x/B + 4/q^2 := by
  have t := r.loss (x := -x) (y := -y) (by linarith)
  rw [neg_div] at t; linarith

/-- Rounded short length. -/
lemma short (h : ℝ) (nn : 0 ≤ h) :
    ∃ n : ℕ, n * log 2 ≤ B*h ∧
      h ≤ n * log 2 / B + 4/q^2 ∧
      (n = 0 ∨ n * log 2 + 2*slack B q ≤ B*h) := by
  by_cases small : B*h ≤ 2*slack B q
  · refine ⟨0, by norm_num; positivity, r.loss' ?_, .inl rfl⟩
    push_cast; linarith [r.slack1]
  let v := B*h - 2*slack B q
  have p : 0 < log 2 := by linarith [log2]
  let n := ⌊v / log 2⌋₊
  have lo : n * log 2 ≤ v := (le_div_iff₀ p).mp
    (Nat.floor_le (div_nonneg (by unfold v;linarith) p.le))
  have hi : v < (n+1)*log 2 := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  dsimp only [v] at lo hi
  exact ⟨n, by linarith [r.slack1], r.loss' (by linarith [r.slack1,log2]),
    .inr (by linarith)⟩

/-- Bit allocation above rate (or within allowed loss for all bits). -/
lemma long (h : ℝ) (nn : 0 ≤ h)
    (not_all : ¬ Nat.card I * log 2 / B ≤ h + 4/q^2) :
    ∃ n ≤ Nat.card I, n * log 2 / B ≤ h + 4/q^2 ∧
      B*h + 2*slack B q ≤ n * log 2 := by
  let v := B*h + 2*slack B q
  have p : 0 < log 2 := by linarith [log2]
  let n := ⌈v / log 2⌉₊
  have lo : v ≤ n * log 2 := (div_le_iff₀ p).mp (Nat.le_ceil _)
  have pv : 0 ≤ v := add_nonneg (by positivity) (by linarith [r.slack1])
  have hi : (n-1 : ℝ)*log 2 < v := (lt_div_iff₀ p).mp
    (by linarith [show (n:ℝ) < v/log 2 + 1 from Nat.ceil_lt_add_one (by positivity)])
  have small := r.loss (x := n * log 2) (y := h) (by unfold v at hi; linarith [r.slack1,log2])
  refine ⟨n,?_,small,lo⟩
  by_contra! e
  exact not_all (le_trans (by gcongr) small)
