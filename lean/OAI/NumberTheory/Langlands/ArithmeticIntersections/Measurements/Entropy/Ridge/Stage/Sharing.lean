module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage

/-!
# Sharing the price over sectors

A balanced binary split of a broad sector into grid sectors,
tracking price times aperture. Log overhead is absorbed at order q.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage

open Real (log)
open Finset

variable (p : Stage) (base : ℕ) {x : ℝ} (hx : -4 ≤ x)
include hx

private theorem split_pair {i k l : ℕ} (h : i < k) (h' : k < l) :
    p.price base h x * p.weight i k + p.price base h' x * p.weight k l ≤
      (p.price base (h.trans h') x + 2*p.s*p.d) * p.weight i l := by
  let r := p.room base (h.trans h')
  let f (Y) := r.F p.q x (x+p.t) p.N Y p.s
  have va := r.valid p.hq (p.tx x) p.hN
  have sm : 0 < p.weight i l := p.weight_pos (h.trans h')
  obtain ⟨X, hX, val⟩ := r.near_B p.hq (p.tx x) p.hN p.s zero_lt_one
  obtain ⟨Y, Z, hy, hz, ent, ht⟩ := p.S.split va hX
    (p.z_strict h) (p.z_strict h') (div_pos sm r.hu)
  change f X ≤ p.price base (h.trans h') x + 1 at val
  change (X.entropy - p.d * log 2) * p.weight i l ≤
    Y.entropy * p.weight i k + Z.entropy * p.weight k l at ent
  change Y.height * p.weight i k + Z.height * p.weight k l ≤
    X.height * p.weight i l + p.weight i l / r.u at ht

  have c₁ := r.p_nonneg (p.tx x)
  have c₂ := (r.p_le (y := x+p.t) hx).trans p.sh
  have := p.s0
  have := p.d0
  have := r.hu
  calc
    _ ≤ f Y * p.weight i k + f Z * p.weight k l :=
      add_le_add
        (mul_le_mul_of_nonneg_right ((p.room base h).B_le p.hq (p.tx x) p.hN p.s0.le hy)
          (p.weight_pos h).le)
        (mul_le_mul_of_nonneg_right ((p.room base h').B_le p.hq (p.tx x) p.hN p.s0.le hz)
          (p.weight_pos h').le)
    _ ≤ (f X + (r.p x (x+p.t) + p.s) * p.d * log 2 + 1) * p.weight i l := by
      dsimp only [f, Room.F, Room.D]
      linear_combination
        (r.p x (x+p.t) + p.s) * ent + r.u * ht +
        mul_div_cancel₀ (p.weight i l) r.hu.ne' +
        (p.s*(r.d * log p.N - p.q * (x+p.t-x))) * p.weight_add i k l
    _ ≤ _ := by
      have h₁ : 100 ≤ p.s * p.d := p.sh.trans (le_mul_of_one_le_right p.s0.le p.hd)
      apply mul_le_mul_of_nonneg_right _ sm.le
      linear_combination val + ((r.p x (x+p.t) + p.s)*p.d)*log2_hi.le +
        (0.70*p.d)*c₂ + 0.60*h₁


omit hx in
private theorem log_drop {m n : ℕ} (hm : 0 < m) (h : 3*m ≤ 2*n) :
    2*p.s*p.d + 10*p.s*p.d*log m ≤ 10*p.s*p.d*log n := by
  have hn : 0 < n := by omega
  have sm : (m:ℝ)/n ≤ 2/3 := by
    field_simp
    rw [mul_comm (m:ℝ), mul_comm (n:ℝ)]
    exact_mod_cast h
  have d := Real.log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)/n)
  rw [Real.log_div (by positivity) (by positivity)] at d
  have := p.s0
  have := p.d0
  have : 2 + 10*log m ≤ 10*log n := by linarith
  linear_combination (p.s*p.d) * this

/-- Shared price with cushion (for later per-sector incidentals), times aperture. -/
@[expose] public def ticket (i) (x : ℝ) :=
  (p.price base (Nat.lt_succ_self i) x + 2*p.q) * p.weight i (i+1)

omit hx in
theorem ticket_nonneg (i) (x : ℝ) : 0 ≤ p.ticket base i x :=
  mul_nonneg (add_nonneg (p.price_nonneg ..) (by positivity))
    (p.weight_pos (Nat.lt_succ_self _)).le

private theorem split_aux (i n : ℕ) (hn : 0 < n) :
    (∑ j ∈ range n, p.ticket base (i+j) x) ≤
      (p.price base (show i < i+n by omega) x + (2*p.q + 10*p.s*p.d*log n)) *
        p.weight i (i+n) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hp : n = 1
    · subst n
      simp [ticket]

    obtain ⟨m, k, rfl, gm, gk⟩ :
        ∃ m k, n = m+k ∧ 3*m ≤ 2*(m+k) ∧ 3*k ≤ 2*(m+k) :=
      ⟨n/2, n-n/2, by omega⟩
    have h₁ : i < i+m := by omega
    have h₂ : i+m < i+m+k := by omega
    have := p.weight_pos h₁
    have := p.weight_pos h₂
    rw [sum_range_add]
    simp_rw [← Nat.add_assoc]
    refine le_trans (add_le_add (ih m (by omega) _ (by omega))
      (ih k (by omega) _ (by omega))) ?_
    linear_combination
      p.split_pair base hx h₁ h₂ +
      p.weight i (i+m) * p.log_drop (by omega) gm +
      p.weight (i+m) (i+m+k) * p.log_drop (by omega) gk +
      (2*p.q + 10*p.s*p.d*log ((m+k:ℕ):ℝ) - 2*p.s*p.d) * p.weight_add i (i+m) (i+m+k)

theorem sum_ticket :
    (∑ j ∈ range p.J, p.ticket base (base+j) x) ≤
      (p.price base (p.block base) x + 3*p.q) * p.weight base (base+p.J) :=
  (p.split_aux base hx base p.J p.hJ).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (by linarith [p.sd_log]))
    (p.weight_pos (p.block base)).le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage
