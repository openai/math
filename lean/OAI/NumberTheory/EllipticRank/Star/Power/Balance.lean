module

public import OAI.NumberTheory.RankCircuits.Modular.Rates

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Pump

open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor

variable {X I : Type} [Fintype I]

/-- One-slot balance law. `r` controls rate (three times this many bits);
`d` the denominator budget; `k` a low bound budget. -/
structure Balanced (A B r d k : ℕ) (L H : I → ℕ) (z : I → X → ℚ) : Prop where
  kraft : ∑ i, ((2:ℚ) ^ (L i + H i))⁻¹ ≤ 2 ^ r
  high (i x) : Whole (z i x * 2 ^ d / 2 ^ (B * H i))
  low (x) (s : ℕ) (f : ℕ → ℚ) (hf : ∀ l, |f l| ≤ 2 ^ (s + A*l)) :
    |∑ i, f (L i) * z i x| ≤ 2 ^ (s+k)

def tally {J : Type} [Fintype J] (L : I → ℕ) (w : J → I) : ℕ :=
  ∑ j, L (w j)

def message {J : Type} [Fintype J] (z : I → X → ℚ) (w : J → I) (x : J → X) : ℚ :=
  ∏ j, z (w j) (x j)

variable {A B r d k : ℕ} {L H : I → ℕ} {z : I → X → ℚ}

private theorem low_power (h : Balanced A B r d k L H z)
    (n : ℕ) (x : Fin n → X) (s : ℕ) (f : ℕ → ℚ) (hf : ∀ l, |f l| ≤ 2 ^ (s + A*l)) :
    |∑ w, f (tally L w) * message z w x| ≤ 2 ^ (s + k*n) := by
  induction n generalizing s f with
  | zero => simpa [tally, message] using hf 0
  | succ n ih =>
    let y (j : Fin n) := x j.succ
    let g (l : ℕ) := ∑ w, f (l + tally L w) * message z w y
    have hg (l) : |g l| ≤ 2 ^ (s + k*n + A*l) := by
      rw [add_right_comm s]
      exact ih y _ (fun t => f (l+t)) (fun t => by
        simpa only [mul_add, ← add_assoc] using hf (l+t))
    have e : (∑ w, f (tally L w) * message z w x) = ∑ i, g (L i) * z i (x 0) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold g
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [message, tally, Fin.prod_univ_succ, Fin.sum_univ_succ,
        Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, y]
      ring
    rw [e, Nat.mul_succ, ← add_assoc]
    exact h.low (x 0) _ g hg

theorem Balanced.power (h : Balanced A B r d k L H z) (n : ℕ) :
    Balanced A B (r*n) (d*n) (k*n)
      (tally L (J := Fin n)) (tally H) (message z) where
  kraft := by
    simp only [tally, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_inv_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin n) i => ((2:ℚ) ^ (L i + H i))⁻¹)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h.kraft _
  high w x := by
    have g : Whole (∏ j, z (w j) (x j) * 2 ^ d / 2 ^ (B * H (w j))) :=
      Whole.prod fun _ _ => h.high ..
    rwa [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      ← Finset.mul_sum] at g
  low := low_power h n

/-- Kept words/material. -/
def keep (L H : I → ℕ) (r : ℕ) : Finset I :=
  Finset.univ.filter fun i => L i ≤ r ∧ H i ≤ r

theorem Balanced.count (h : Balanced A B r d k L H z) :
    (keep L H r).card ≤ 2 ^ (3*r) := by
  have b : ((keep L H r).card : ℚ) * (2 ^ (r+r))⁻¹ ≤ 2 ^ r := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans ?_ h.kraft
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (keep L H r)) (fun _ _ _ => by positivity))
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hl,hg⟩ := (Finset.mem_filter.mp hi).2
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ one_le_two (add_le_add hl hg))
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add,
    show r+(r+r) = 3*r by omega] at b
  exact_mod_cast b

theorem Balanced.error (h : Balanced A B r d k L H z)
    {b : ℕ} (hA : k+b ≤ A*r) (hB : d+b ≤ B*r) (x : X) :
    Error b ((∑ i, z i x) - ∑ i ∈ keep L H r, z i x) := by
  let s := Finset.univ.filter fun i => L i ≤ r
  let bad := s.filter fun i => ¬ H i ≤ r
  let t := Finset.univ.filter fun i => ¬ L i ≤ r
  have e : ((∑ i, z i x) - ∑ i ∈ keep L H r, z i x) =
      (∑ i ∈ t, z i x) + ∑ i ∈ bad, z i x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => L i ≤ r)]
    change ((∑ i ∈ s, z i x) + _) - _ = _
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => H i ≤ r)]
    have : (s.filter fun i => H i ≤ r) = keep L H r := Finset.filter_filter ..
    rw [this]
    dsimp [bad, t]
    ring
  have high : Whole ((∑ i ∈ bad, z i x) / 2 ^ b) := by
    rw [Finset.sum_div]
    apply Whole.sum
    intro i hi
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (hB.trans (Nat.mul_le_mul_left B
      (le_of_not_ge (Finset.mem_filter.mp hi).2)))
    have g := (h.high i x).mul (Whole.two_pow c)
    have eq : z i x * 2 ^ d / 2 ^ (B * H i) * 2 ^ c = z i x / 2 ^ b := by
      rw [hc, pow_add, pow_add]
      field_simp
    rwa [eq] at g
  let f (l : ℕ) : ℚ := if ¬ l ≤ r then 2 ^ (k+b) else 0
  have hf (l) : |f l| ≤ 2 ^ (0+A*l) := by
    rw [zero_add]
    unfold f
    split
    · rename_i hl
      rw [abs_of_pos (by positivity)]
      exact pow_le_pow_right₀ one_le_two (hA.trans (Nat.mul_le_mul_left _ (le_of_not_ge hl)))
    · rw [abs_zero]; positivity
  have g := h.low x 0 f hf
  simp only [f, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum, zero_add] at g
  change |2 ^ (k+b) * ∑ i ∈ t, z i x| ≤ _ at g
  rw [abs_mul, abs_of_pos (by positivity), pow_add, mul_assoc] at g
  have low : |∑ i ∈ t, z i x| ≤ (2 ^ b)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_iff_right₀ (show (0:ℚ) < 2 ^ k by positivity)).mp (by rw [mul_one]; exact g)
  obtain ⟨a,ha⟩ := high
  rw [div_eq_iff (by positivity), mul_comm] at ha
  exact ⟨a, by rwa [e, ha, add_sub_cancel_right]⟩

/-- Error result with a permutation-stable kept set. -/
structure Train (bits prec : ℕ) (target : X → ℚ) (letter : I → X → ℚ) where
  use (n : ℕ) : Finset (Fin n → I)
  card (n) : (use n).card ≤ 2 ^ (bits * n)
  perm (n) (σ : Equiv.Perm (Fin n)) (w : Fin n → I) :
    w ∘ σ ∈ use n ↔ w ∈ use n
  error (n) (x) : Error (prec*n) (tpow target n x - ∑ w ∈ use n, message letter w x)

def balancedTrain {target : X → ℚ} (e : ∀ x, target x = ∑ i, z i x)
    (h : Balanced A B r d k L H z)
    {b : ℕ} (hA : k+b ≤ A*r) (hB : d+b ≤ B*r) :
    Train (3*r) b target z where
  use n := keep (tally L) (tally H) (r*n)
  card n := by simpa [mul_assoc] using (h.power n).count
  perm n σ w := by
    have g (f) : tally f (w ∘ σ) = tally f w := Equiv.sum_comp σ (fun i => f (w i))
    simp [keep, g]
  error n x := by
    rw [tpow_apply]
    simp_rw [e]
    rw [Fintype.prod_sum]
    exact (h.power n).error (by rw [← add_mul, ← mul_assoc]; gcongr)
      (by rw [← add_mul, ← mul_assoc]; gcongr) x

end Pump
end OAI.NumberTheory.EllipticRank.Star
