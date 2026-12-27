module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.Route

@[expose] public noncomputable section

/-!
# Magnitudes of the scalings

The rank normalization `advance` has log −T²/2 up to O(log N);
Δ/T scales as N^{−(g+4)/2} up to powers of log N.
The cost of every level of the starting bank is exponentially smaller
still. We give explicit bounds.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Ready

open Real Finset

variable {ι : Type} [Fintype ι] {r : Round ι} (hr : r.Ready) (s : Stage r)
include hr

lemma L_T : r.L ≤ s.T := hr.L_N'.trans (hr.N_T s)

lemma q_advance : s.q ≤ s.advance := by
  rw [Stage.advance]
  exact ((le_mul_of_one_le_right (hr.q_pos s).le hr.one_le_L).trans (hr.q_prize s)).trans
    (le_mul_of_one_le_right ((mul_pos (hr.q_pos s) hr.L_pos).le.trans (hr.q_prize s))
      (one_le_prod₀ (fun i _ => hr.K_one s i)))

lemma prize_power : s.prize ≤ s.q * s.T^4 := by
  rw [Stage.prize]
  apply (mul_le_mul_of_nonneg_left (hr.purse_le s) (Nat.cast_nonneg r.k)).trans
  stage_pos hr.toOk s
  have : (0:ℝ) < r.k := by exact_mod_cast r.k_pos
  have : (0:ℝ) < r.M := by exact_mod_cast r.M_pos
  have := hr.q_pos s
  have a := hr.M_hi s
  have b := hr.k_L
  have c := hr.N_T s
  have d := hr.L_N
  have e := hr.one_le_L
  powerlog a b c d e ⊢
  linarith only [a,b,c,d,e]

lemma advance_power : s.advance ≤ s.q * s.T^(4+3*r.D) := by
  have dim : Fintype.card (WithBot ι) = r.D := by
    change Fintype.card (Option ι) = _
    simp [Round.D, Nat.card_eq_fintype_card]
  rw [Stage.advance,pow_add,← mul_assoc,pow_mul,← dim,← card_univ,← prod_const]
  refine mul_le_mul (hr.prize_power s) (prod_le_prod₀ ?_ ?_) ?_
    (mul_nonneg (hr.q_pos s).le (pow_nonneg (hr.T_pos s).le _))
  · exact fun i _ => (hr.K_pos s i).le
  · exact fun i _ => hr.K_cube s i
  · exact prod_nonneg fun i _ => (hr.K_pos s i).le

lemma log_T_eq : log s.T = (100*r.D) * r.L := by
  rw [hr.T_eq,log_pow,L]
  push_cast
  rfl

lemma advance_log :
    |log s.advance + s.T^2/2| ≤ ((4+3*r.D) * (100*r.D)) * r.L := by
  have l := log_le_log (hr.q_pos s) (hr.q_advance s)
  have h := log_le_log (hr.advance_pos s) (hr.advance_power s)
  rw [log_mul (hr.q_pos s).ne' (pow_pos (hr.T_pos s) _).ne', log_pow] at h
  rw [mul_assoc, ← hr.log_T_eq]
  rw [hr.log_q] at h l
  push_cast at h
  have t := log_nonneg (hr.T_one s)
  rw [abs_le]
  exact ⟨by linear_combination l+(3+3*r.D)*t, by linear_combination h+t⟩

lemma zoom_rate :
    s.Δ^2 / s.T^2 * (r.N:ℝ)^(r.D+3) ∈ Set.Icc (1/r.L^2) (r.L^(r.D+8)) := by
  rw [Stage.Δ]
  stage_pos hr.toOk s
  obtain ⟨l,u⟩ := hr.Λ_rate s
  constructor
  · have a := hr.W_lo
    powerlog a l ⊢
    linear_combination a+l
  · have a := hr.W_hi
    powerlog a u ⊢
    linear_combination a+u

lemma zoom_le : s.Δ ≤ s.T := by
  have a : r.L^(r.D+8) ≤ (r.N:ℝ)^(r.D+3) :=
    (pow_le_pow_right₀ hr.one_le_L
      (by omega : r.D+8 ≤ 100*(r.D+3))).trans
      (by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hr.L_pos.le _) hr.L_N _)
  stage_pos hr.toOk s
  have h := (hr.zoom_rate s).2.trans a
  powerlog h ⊢
  linear_combination h/2

lemma zoom_one : 1 ≤ s.Δ := by
  rw [Stage.Δ]
  stage_pos hr.toOk s
  have a := hr.W_lo
  have b := hr.Λ_ten s
  have c := hr.L_N'
  have d := hr.one_le_N
  powerlog a b c d ⊢
  linear_combination a/2+b+c/2+19*d/2

lemma midnight_power : r.overhead * s.T^(4+3*r.D) * r.tiny * s.Δ ≤ exp (-2*s.T^2) := by
  stage_pos hr.toOk s
  have := r.tiny_pos
  rw [Round.overhead, ← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow,hr.log_tiny s,log_exp]
  push_cast
  have a := (log_le_self hr.L_pos.le).trans (hr.L_T s)
  have b := log_le_self (hr.T_pos s).le
  have c := (log_le_self (hr.Δ_pos s).le).trans (hr.zoom_le s)
  have d : (r.D:ℝ)+1 ≤ s.T := by linarith only [hr.D_up,hr.L_T s]
  have e := hr.T_one s
  have f : 39 ≤ s.T := (by norm_num : (39:ℝ) ≤ 1000).trans (hr.thousand_T s)
  linear_combination (32*((r.D:ℝ)+1))*a + (4+3*(r.D:ℝ))*b + c + 35*s.T*d + 2*s.T*e + s.T^2*f

lemma midnight_est {c : ℝ} (hc : 0 ≤ c)
    (h : (c+1)*(s.q * r.L) ≤ r.overhead * s.advance) :
    c * r.tiny * s.Δ ≤ exp (-2*s.T^2) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ r.tiny_pos.le)
    (hr.Δ_pos s).le).trans (hr.midnight_power s)
  rw [← mul_le_mul_iff_left₀ (hr.q_pos s)]
  apply (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (le_mul_of_one_le_right (hr.q_pos s).le hr.one_le_L)
    (hr.q_pos s).le (add_nonneg hc zero_le_one)).trans
  rw [mul_assoc,mul_comm _ s.q]
  exact h.trans (mul_le_mul_of_nonneg_left (hr.advance_power s)
    (zero_le_one.trans hr.overhead_one))

lemma midnight_small : exp (-2*s.T^2) ≤ s.advance / r.N := by
  stage_pos hr.toOk s
  apply le_trans _ (div_le_div_of_nonneg_right (hr.q_advance s) hr.N_pos.le)
  rw [← log_le_log_iff (exp_pos _) (div_pos (hr.q_pos s) hr.N_pos),log_exp,
    log_div (hr.q_pos s).ne' hr.N_pos.ne',hr.log_q]
  have t : 2*s.T ≤ s.T^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hr.thousand_T s])
      (hr.T_pos s).le
  linarith only [log_le_self (hr.T_pos s).le,log_le_self hr.N_pos.le,hr.N_T s,t,sq_nonneg s.T]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Ready
