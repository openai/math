module

public import OAI.NumberTheory.ABC.Effective.Fold.ExpansionBounds
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.ABC.Transport.ExpansionPath
import OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Expansion Real

variable (p : Params)

private lemma s_big : 1000 ≤ p.s := by
  have h : (1000 : ℝ) ≤ p.s := le_trans (by norm_num) p.s_lo
  exact_mod_cast h

private lemma X_big : 10 ≤ p.X :=
  (le_trans (by norm_num) p.s_lo).trans (p.s_le_k.trans p.k_le_X)

private lemma s_fourth : (p.s : ℝ) ^ 4 ≤ p.X :=
  (pow_le_pow_right₀ p.one_le_s (by decide : 4 ≤ 300)).trans (p.s_pow.trans p.k_le_X)

private lemma exp_control {C : ℝ} (h : C ≤ (p.s : ℝ) ^ 300) : exp C ≤ p.X :=
  (exp_le_exp.mpr h).trans (p.k_lo.trans p.k_le_X)

private lemma grid_mono {A : ℝ} (h : 1 ≤ A) : Monotone (level p.s A) :=
  fun _ _ he =>
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) he)
      (zero_le_one.trans h)

private lemma step_count {A : ℝ} (j : ℕ)
    (hA : 1 ≤ A) (hj : level p.s A j ≤ p.H) :
    (j : ℝ) ≤ p.X ^ 2 := by
  have hs2 : (p.s : ℝ) ^ 2 ≤ p.X :=
    (pow_le_pow_right₀ p.one_le_s (by decide)).trans (s_fourth p)
  have hden : 8 * (p.s : ℝ) + 1 ≤ p.X := by
    refine le_trans ?_ hs2
    nlinarith only [p.s_lo]
  have hr : 1 / p.X ≤ log (1 + 1 / (8 * p.s)) := calc
    _ ≤ 1 / (8 * (p.s : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hden
    _ = 1 - (1 + 1 / (8 * (p.s : ℝ)))⁻¹ := by
      have := p.s_pos
      field_simp
      ring
    _ ≤ _ := one_sub_inv_le_log_of_pos (by positivity)
  rw [sq, ← div_le_iff₀ p.X_pos]
  calc
    _ ≤ log ((1 + 1 / (8 * (p.s : ℝ))) ^ j) := by
      rw [log_pow, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ log p.H := log_le_log (by positivity)
      ((le_mul_of_one_le_right (by positivity) hA).trans hj)
    _ ≤ _ := p.log_H

private lemma box_size {C : ℝ} (hc : (p.s : ℝ) ^ 4 ≤ C) (hC : C ≤ p.H) :
    log (Fintype.card (Box p.s C)) ≤ p.X * p.H := by
  have : 4 * (p.s : ℝ) ^ 3 ≤ p.X := by
    refine le_trans ?_ (s_fourth p)
    rw [pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (by positivity)
  exact (boxTheorems.log_card (s_big p) hc).trans
    (mul_le_mul this hC ((by positivity : (0 : ℝ) ≤ (p.s : ℝ) ^ 4).trans hc) p.X_pos.le)

private lemma allowance {A d : ℝ} (hA : A ≤ (p.s : ℝ) ^ 300) (hd : 1 ≤ d) :
    1 / p.X ≤ exp (-A / d) := by
  have : A / d ≤ (p.s : ℝ) ^ 300 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hd)]
    exact hA.trans (le_mul_of_one_le_right (by positivity) hd)
  rw [neg_div, exp_neg, one_div]
  exact (inv_le_inv₀ p.X_pos (exp_pos _)).mpr (exp_control p this)

private lemma sigma_floor {A C B : ℝ}
    (hA : A ≤ (p.s : ℝ) ^ 300) (hc : 1 ≤ C) (hb : 0 < B) (hB : B ≤ p.H) :
    1 / p.X ^ 510 ≤ strip p.s A * √(C / B) := by
  have hs : 1 / p.X ≤ strip p.s A := allowance p hA (by linarith only [p.s_lo])
  have hX := p.one_le_X
  have ht : 1 / p.X ^ 500 ≤ √(C / B) := by
    apply le_sqrt_of_sq_le
    rw [div_pow, one_pow, ← pow_mul, show 500 * 2 = 1000 from rfl, ← p.H_eq]
    exact div_le_div₀ (zero_le_one.trans hc) hc hb hB
  calc
    _ ≤ 1 / p.X ^ 501 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hX (by decide))
    _ = (1 / p.X) * (1 / p.X ^ 500) := by rw [pow_succ' _ 500, one_div_mul_one_div]
    _ ≤ _ := mul_le_mul hs ht (by positivity) (exp_pos _).le

private lemma step_size {C C' : ℝ}
    (hc : (p.s : ℝ) ^ 4 ≤ C) (h : C ≤ C') (hC : C' ≤ p.H)
    {m ν : ℕ} (mp : 0 < m) (νp : 0 < ν)
    (hm : (m : ℝ) ≤ exp (C / 4)) (hν : (ν : ℝ) ≤ p.q) :
    log (Fintype.card (Box p.s C' × Box p.s C × Fin m × Fin ν)) ≤ p.X ^ 2 * p.H := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hn : log ν ≤ 4 * p.H := calc
    _ ≤ log (p.H ^ 4) := log_le_log (by positivity) (hν.trans p.q_hi)
    _ ≤ _ := by
      rw [log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (log_le_self p.H_pos.le) (by norm_num)
  have hmin : 10 * p.H ≤ p.X * p.H :=
    mul_le_mul_of_nonneg_right (X_big p) p.H_pos.le
  have hp := p.H_pos.le
  calc
    _ ≤ p.X * p.H + (p.X * p.H + (C / 4 + 4 * p.H)) := by
      rw [log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      exact add_le_add (box_size p (hc.trans h) hC)
        (add_le_add (box_size p hc (h.trans hC))
          (add_le_add ((log_le_iff_le_exp (by positivity)).mpr hm) hn))
    _ ≤ 10 * (p.X * p.H) := by linarith only [hmin, h, hC, hp]
    _ ≤ _ := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (X_big p) (mul_nonneg p.X_pos.le hp)

variable {I : Type} {R : Routing (G p.s ℤ) (Option I → ℝ)}

/-- In a single expansion step the word has length at most `X`.
Folding adds at most `X * (q * X ^ 600)` in height cost
and `X * (1 / X ^ 40)` in leakage to the scheduled bounds. -/
private lemma step (can : CanMove p R) {C C' σ h ℓ : ℝ}
    (next : C' = (1 + 1 / (8 * (p.s : ℝ))) * C) (hle : C ≤ C') (hC : C' ≤ p.H)
    (budget : Funded p.s p.σ.a C σ h ℓ) (floor : 1 / p.X ^ 510 ≤ σ) :
    ∃ D : ℕ, log D ≤ p.X ^ 2 * p.H ∧
      Routing.Shuttle R (fun g : Box p.s C => g.val) (fun g : Box p.s C' => g.val)
        (labelCost (p.q * h) (p.X * (p.q * p.X ^ 600))) (ℓ + p.X * (1 / p.X ^ 40)) D := by
  obtain ⟨m, ν, mp, νp, nodes, samples, moves⟩ := can σ floor budget.small
  have : NeZero m := ⟨mp.ne'⟩
  have : NeZero ν := ⟨νp.ne'⟩
  have hm := nodes.trans budget.offsets
  have lines : Lines R (fun j : Fin m × Fin ν => (j.1.val : ℤ)) C
      (labelCost (charge C m ν) (p.q * p.X ^ 600))
      (10 * (p.s : ℝ) ^ 3 * σ / p.σ.a + 1 / p.X ^ 40) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact (Nat.cast_le.mpr j.1.isLt.le).trans hm
    · intro i g t ht
      have r := moves i g t
      simp only [simple_add, ← mul_assoc] at r
      apply R.mono r _ le_rfl
      rintro (_ | i')
      · rw [labelCost_none, labelCost_none, charge]
        gcongr
      · exact le_rfl
  have length := boxTheorems.wordLength_le (s_big p)
  have length' : (wordLength p.s : ℝ) ≤ p.X :=
    length.trans (exp_control p (pow_le_pow_right₀ p.one_le_s (by decide)))
  have hX := p.X_pos
  have sh := word_shuttle boxTheorems (s_big p) budget.scale next lines
  refine ⟨_, ?_, sh.mono ?_ ?_⟩
  · exact step_size p budget.scale hle hC mp νp hm
      (samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny))
  · rintro (_ | i)
    · rw [Pi.smul_apply, nsmul_eq_mul, labelCost_none, labelCost_none]
      exact budget.height (by positivity) length
        (by positivity) (by positivity) (by positivity) nodes samples
    · rw [Pi.smul_apply, nsmul_eq_mul, labelCost_some, labelCost_some]
      exact mul_le_mul_of_nonneg_right length' (by positivity)
  · have clean := budget.leakage (by positivity) length
    unfold fee at clean
    linear_combination clean + (1 / p.X ^ 40) * length'

private lemma path (can : CanMove p R)
    {A : ℝ} (hA : (p.s : ℝ) ^ 4 ≤ A) (j : ℕ) (hj : level p.s A j ≤ p.H)
    {σ h ℓ : ℕ → ℝ}
    (budget : ∀ i < j, Funded p.s p.σ.a (level p.s A i) (σ i) (h i) (ℓ i))
    (floor : ∀ i < j, 1 / p.X ^ 510 ≤ σ i) :
    ∃ D : ℕ, log D ≤ (j + 1 : ℝ) * (p.X ^ 2 * p.H) ∧
      Routing.Shuttle R (fun g : Box p.s A => g.val) (fun g : Box p.s (level p.s A j) => g.val)
        (labelCost (p.q * ∑ i ∈ Finset.range j, h i) (j * (p.X * (p.q * p.X ^ 600))))
        ((∑ i ∈ Finset.range j, ℓ i) + j * (p.X * (1 / p.X ^ 40))) D := by
  induction j with
  | zero =>
    rw [show level p.s A 0 = A from by simp [level]] at hj ⊢
    simp only [Nat.cast_zero, zero_add, zero_mul, one_mul,
      Finset.range_zero, Finset.sum_empty, mul_zero]
    rw [show labelCost (I := I) 0 0 = 0 by funext i; cases i <;> rfl]
    refine ⟨_, ?_, Routing.Shuttle.refl _ _⟩
    exact (box_size p hA hj).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ p.one_le_X (by decide)) p.H_pos.le)
  | succ j ih =>
    have hle := grid_mono p ((one_le_pow₀ p.one_le_s).trans hA) (Nat.le_succ j)
    obtain ⟨D, size, sh⟩ := ih (hle.trans hj)
      (fun i hi => budget i (Nat.lt_succ_of_lt hi))
      (fun i hi => floor i (Nat.lt_succ_of_lt hi))
    obtain ⟨D', size', sh'⟩ := step p can (level_succ p.s A j) hle hj
      (budget j (Nat.lt_succ_self _)) (floor j (Nat.lt_succ_self _))
    rw [Nat.cast_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨_, ?_, (sh.trans sh').mono ?_ ?_⟩
    · rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr sh.pos.ne')
        (Nat.cast_ne_zero.mpr sh'.pos.ne'), add_mul, one_mul]
      exact add_le_add size size'
    · rintro (_ | i)
      · rw [Pi.add_apply, labelCost_none, labelCost_none, labelCost_none, mul_add]
      · rw [Pi.add_apply, labelCost_some, labelCost_some, labelCost_some, add_mul, one_mul]
    · rw [add_mul, one_mul, add_add_add_comm]

/-- Abstract expansion from elementary moves. -/
public theorem expand (can : CanMove p R) : CanExpand p R := by
  intro A j B lo hi grid hj
  subst B
  rw [← p.H_eq] at hj
  have hs : 10 ^ 6 ≤ (p.s : ℝ) := le_trans (by norm_num) p.s_lo
  have ha : p.σ.a = 1 / (p.s : ℝ) ^ 7 := rfl
  obtain ⟨σ, h, ℓ, floor, budget, height, leak⟩ :=
    scheduled_with_lower_bound (L := A) hs (a := p.σ.a) (by rw [ha]; positivity)
      (le_self_pow₀ p.one_le_s (by decide : 7 ≠ 0)) (by rw [ha, one_div_one_div])
      (by rw [← pow_mul]; exact lo) j
  have low : (p.s : ℝ) ^ 4 ≤ A := (pow_le_pow_right₀ p.one_le_s (by decide)).trans lo
  have one : 1 ≤ A := (one_le_pow₀ p.one_le_s).trans low
  have high := hi.trans (pow_le_pow_right₀ p.one_le_s (by decide : 220 ≤ 300))
  have hlev (i : ℕ) : 1 ≤ level p.s A i := le_trans
    (by simpa [level] using one) (grid_mono p one (Nat.zero_le i))
  have count := step_count p j one hj
  obtain ⟨D, size, sh⟩ := path p can low j hj budget (fun i hi' =>
    (sigma_floor p high (hlev i) (zero_lt_one.trans_le (hlev j)) hj).trans (floor i hi'))
  have hX := p.one_le_X
  refine ⟨D, size.trans ?_, sh.mono ?_ ?_⟩
  · have hcount : (j + 1 : ℝ) ≤ p.X ^ 3 := calc
      _ ≤ 2 * p.X ^ 2 := by linarith only [count, one_le_pow₀ (n := 2) hX]
      _ ≤ _ := by
        rw [pow_succ' _ 2]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (X_big p)) (sq_nonneg _)
    rw [p.H_eq]
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hX (by decide)
  · rintro (_ | i)
    · rw [labelCost_none, labelCost_none, mul_assoc]
      exact mul_le_mul_of_nonneg_left height (by positivity)
    · rw [labelCost_some, labelCost_some, mul_left_comm p.X (p.q : ℝ), mul_left_comm _ (p.q : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
      rw [← pow_succ', ← pow_add]
      exact pow_le_pow_right₀ hX (by decide)
  · rw [two_mul]
    refine add_le_add leak (le_trans ?_ (allowance p high (by linarith only [p.s_lo])))
    refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
    rw [← mul_assoc, mul_one_div, ← pow_succ, div_le_div_iff₀ (by positivity) p.X_pos,
      one_mul, ← pow_succ]
    exact pow_le_pow_right₀ hX (by decide)

end OAI.NumberTheory.ABC.Effective.Fold
