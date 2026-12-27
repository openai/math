module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Balls

/-!

# Near-full entropy growth

Exhausting the entropy upper bound via a geometric progression.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

def Near {P : Probe.{0}} {X : P.RAb} (S : ℝ → X.Part) (d : ℝ) : Prop :=
  ∀ s < d, ∀ᶠ t in atTop, ENNReal.ofReal (s*t) ≤ h (S t) 0

lemma Near.tight {r : Realization} {i : Type} [Fintype i]
    {S : ℝ → (Q r i).Part} (hs : Near S (Fintype.card i)) {η : ℝ≥0∞}
    {M C : ℝ} (hM : 1 < M) (hC : 1 ≤ C)
    (b : ∀ n : ℕ, n*η + h (S (n * log M)) 0 ≤ h (ball r i (M^n * C)) 0) :
    η = 0 := by
  let d : ℝ := Fintype.card i
  by_contra he
  obtain ⟨e,ep,elt⟩ := exists_between (pos_of_ne_zero he)
  have ef := (elt.trans_le le_top).ne
  have ep' := ENNReal.toReal_pos ep.ne' ef
  let δ := (e.toReal/2)/log M
  have hu := log_pos hM
  have dp : 0 < δ := by unfold δ; positivity
  have low : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((d-δ)*(n*log M)) ≤ h (S (n*log M)) 0 :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hu).eventually (hs (d-δ) (sub_lt_self _ dp))
  have high : ∀ᶠ n : ℕ in atTop, d * (log C + log 2) < n * (e.toReal / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos ep')).eventually (eventually_gt_atTop _)
  obtain ⟨n,ln,hn⟩ := (low.and high).exists
  have radius : 1 ≤ M ^ n * C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM.le) hC
  have est : n*e.toReal + (d-δ)*(n*log M) ≤ d*(log (M^n * C) + log 2) := by
    refine (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (log_nonneg radius) (log_nonneg (by norm_num))))).mp ?_
    refine ENNReal.ofReal_add_le.trans (le_trans ?_ ((b n).trans (h_ball _ radius)))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal ef]
    exact add_le_add (by gcongr) ln
  rw [log_mul (by positivity) (by positivity), log_pow] at est
  have eq : δ * log M = e.toReal/2 := div_mul_cancel₀ _ hu.ne'
  linarith [congrArg (fun x : ℝ => n * x) eq]

lemma log_prime (p : Nat.Primes) : 0 < log p.val :=
  log_pos (by exact_mod_cast p.2.one_lt)

lemma exp_log_prime (p : Nat.Primes) (j : ℕ) : exp (j * log p.val) = (p.val : ℝ)^j := by
  have := p.2.pos
  rw [exp_nat_mul,exp_log (by positivity)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
