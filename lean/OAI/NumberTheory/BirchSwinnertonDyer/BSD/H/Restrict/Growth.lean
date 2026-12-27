module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.PowerLog

/-!
# Estimates for round parameters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real Filter Finset

variable {ι : Type} [Fintype ι]

namespace Round.Ok

variable {r : Round ι} (hr : r.Ok)
include hr

lemma one_le_L : 1 ≤ r.L := le_trans (by norm_num) hr.L_ge

lemma two_le_L : 2 ≤ r.L := le_trans (by norm_num) hr.L_ge

lemma one_le_N : (1:ℝ) ≤ r.N := (one_le_pow₀ hr.one_le_L).trans hr.L_N

omit hr in
lemma ε_pos' (_hr : r.Ok) : 0 < r.ε := r.ε_pos

end Round.Ok

/-- Introduce common positivity facts given an Ok round. -/
scoped macro "round_pos" h:term:max : tactic =>
  `(tactic| (
    have := Round.Ok.L_pos $h
    have := Round.Ok.N_pos $h
    have := Round.Ok.W_pos $h
    have := Round.Ok.tint_pos $h
    have := Round.Ok.ε_pos' $h))

/-- Introduce common positivity facts given an Ok round + stage. -/
scoped macro "stage_pos" h:term:max s:term:max : tactic =>
  `(tactic| (
    round_pos $h
    have := Stage.h_pos $s
    have := Stage.ℓ_pos $s
    have := Round.Ok.V_pos $h $s
    have := Round.Ok.m_pos $h $s
    have := Round.Ok.σ_pos $h $s
    have := Round.Ok.T_pos $h $s
    have := Round.Ok.Λ_pos $h $s
    have := Round.Ok.Δ_pos $h $s))

namespace Round.Ok

variable {r : Round ι} (hr : r.Ok) (s : Stage r)
include hr

lemma den_eq : r.den = r.N := by
  rw [den, max_eq_left (by exact_mod_cast hr.one_le_N)]

omit [Fintype ι] hr in
lemma pad_lo (r : Round ι) : r.L ≤ r.pad :=
  (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

omit [Fintype ι] hr in
lemma ratio_lo (r : Round ι) : √(√r.N) ≤ r.ratio :=
  (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

lemma pad_hi : r.pad ≤ r.L^2 := by
  rw [pad]
  nlinarith only [Nat.ceil_lt_add_one hr.L_pos.le, hr.L_ge]

lemma ratio_hi : r.ratio ≤ r.L * √(√r.N) := by
  have a : 1 ≤ √(√r.N) := by simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hr.one_le_N)
  rw [ratio]
  nlinarith only [Nat.ceil_lt_add_one (zero_le_one.trans a), a, hr.L_ge]

omit [Fintype ι] hr in
lemma scale_lo (r : Round ι) (x) : (r.k:ℝ)^4 ≤ r.scale x :=
  pow_le_pow_right₀ (by exact_mod_cast r.k_pos) (by omega)

omit [Fintype ι] hr in
lemma scale_one (r : Round ι) (x) : 1 ≤ r.scale x :=
  (one_le_pow₀ (by exact_mod_cast r.k_pos)).trans (scale_lo r x)

lemma scale_hi {x} (hx : x ≤ r.turns) : r.scale x ≤ r.L :=
  (pow_le_pow_right₀ (by exact_mod_cast r.k_pos) (by omega)).trans hr.span

omit [Fintype ι] hr in
lemma scale_sep (r : Round ι) {x y} (h : x < y) : r.scale x ≤ r.ε^2 * r.scale y := by
  unfold ε scale
  have : 0 < (r.k:ℝ) := by exact_mod_cast r.k_pos
  rw [one_div, inv_pow, le_inv_mul_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast r.k_pos) (by omega)

lemma depth_coe_lo (i : ι) (x) : 1/(r.N:ℝ) ≤ r.depth i x := by
  rw [r.depth_coe, hr.den_eq]
  exact div_le_div_of_nonneg_right (scale_one r x) hr.N_pos.le

lemma depth_coe_hi (i : ι) {x} (hx : x ≤ r.turns) : r.depth i x ≤ r.L/(r.N:ℝ) := by
  rw [r.depth_coe, hr.den_eq]
  exact div_le_div_of_nonneg_right (hr.scale_hi hx) hr.N_pos.le

local macro "scale_pos" r:term:max h:term:max x:term:max : tactic =>
  `(tactic| (
    round_pos $h
    have := Round.pad_pos $r
    have := Round.ratio_pos $r
    have := Round.scale_pos $r $x))

lemma depth_bot_lo (x) : 1/(r.N:ℝ)^3 ≤ r.depth ⊥ x := by
  rw [r.depth_bot,hr.den_eq]
  scale_pos r hr x
  have a := hr.ratio_hi
  have b := pad_lo r
  have c := scale_one r x
  have d := hr.one_le_N
  powerlog a b c d ⊢
  linarith only [a,b,c,d]

lemma depth_bot_hi {x} (hx : x ≤ r.turns) : r.depth ⊥ x ≤ 1/(r.N:ℝ)^2 := by
  rw [r.depth_bot,hr.den_eq]
  scale_pos r hr x
  have a := ratio_lo r
  have b := hr.pad_hi
  have c := hr.scale_hi hx
  have d := hr.L_N
  have e := hr.one_le_L
  powerlog a b c d e ⊢
  linarith only [a,b,c,d,e]

lemma sweep_lo (x) : 1/(r.N:ℝ)^2 ≤ r.sweep x := by
  rw [r.sweep_def,hr.den_eq]
  scale_pos r hr x
  have a := ratio_lo r
  have b := pad_lo r
  have c := scale_one r x
  have d := hr.one_le_L
  have e := hr.one_le_N
  powerlog a b c d e ⊢
  linarith only [a,b,c,d,e]

lemma sweep_hi {x} (hx : x ≤ r.turns) : r.sweep x ≤ 1/((r.N:ℝ) * √r.N) := by
  rw [r.sweep_def,hr.den_eq]
  scale_pos r hr x
  have a := hr.ratio_hi
  have b := hr.pad_hi
  have c := hr.scale_hi hx
  have d := hr.L_N
  have e := hr.one_le_L
  powerlog a b c d e ⊢
  linarith only [a,b,c,d,e]

lemma thin_band (x) : r.depth ⊥ x ≤ r.sweep x / √r.N := by
  rw [r.depth_bot,r.sweep_def,hr.den_eq]
  scale_pos r hr x
  have a := ratio_lo r
  powerlog a ⊢
  linear_combination 2*a

lemma h_lo : 1/(r.N:ℝ)^3 ≤ s.h := hr.depth_bot_lo _

lemma h_hi : s.h ≤ 1/(r.N:ℝ)^2 := hr.depth_bot_hi (s.turn_le _)

lemma ℓ_lo : 1/(r.N:ℝ)^2 ≤ s.ℓ := hr.sweep_lo _

lemma ℓ_hi : s.ℓ ≤ 1/((r.N:ℝ) * √r.N) := hr.sweep_hi (s.turn_le _)

lemma thin : s.h ≤ s.ℓ / √r.N := hr.thin_band _

lemma v_coe_lo (i : ι) : 1/(r.N:ℝ) ≤ s.v i := hr.depth_coe_lo i _

lemma v_coe_hi (i : ι) : s.v i ≤ r.L/(r.N:ℝ) := hr.depth_coe_hi i (s.turn_le _)

lemma v_coe_strong (i : ι) : (r.k:ℝ)^4 /(r.N:ℝ) ≤ s.v i := by
  rw [s.v_coe,Stage.depth,r.depth_coe,hr.den_eq]
  exact div_le_div_of_nonneg_right (scale_lo _ _) hr.N_pos.le

lemma v_bot_strong : (r.k:ℝ)^4 /(r.N:ℝ)^4 ≤ s.v ⊥ := by
  rw [s.v_bot,Stage.h,Stage.depth,Stage.ℓ,r.depth_bot,r.sweep_def,hr.den_eq]
  scale_pos r hr (s.turn ⊥)
  have : 0 < (r.k:ℝ) := by exact_mod_cast r.k_pos
  have a := pad_lo r
  have b := scale_lo r (s.turn ⊥)
  have c := scale_one r (s.turn ⊥)
  have d := hr.W_hi
  have e := hr.tint_lo
  powerlog a b c d e ⊢
  linear_combination 2*a+b+c+d+e

lemma v_bot_lo : 1/(r.N:ℝ)^4 ≤ s.v ⊥ :=
  (div_le_div_of_nonneg_right (one_le_pow₀ (by exact_mod_cast r.k_pos))
    (pow_pos hr.N_pos _).le).trans (hr.v_bot_strong s)

lemma v_bot_hi : s.v ⊥ ≤ r.L^7/(r.N:ℝ)^4 := by
  rw [s.v_bot,Stage.h,Stage.depth,Stage.ℓ,r.depth_bot,r.sweep_def,hr.den_eq]
  scale_pos r hr (s.turn ⊥)
  have a := hr.pad_hi
  have b := hr.scale_hi (s.turn_le ⊥)
  have c := hr.W_lo
  have d := hr.tint_hi
  powerlog a b c d ⊢
  linear_combination 2*a+2*b+c+d

lemma v_min_strong (i : WithBot ι) : 1/(r.N:ℝ)^4 ≤ s.v i := by
  cases i with
  | bot => exact hr.v_bot_lo s
  | coe i =>
    exact (one_div_le_one_div_of_le hr.N_pos
      (le_self_pow₀ hr.one_le_N (by decide))).trans (hr.v_coe_lo s i)

lemma v_min (i : WithBot ι) : 1/(r.N:ℝ)^5 / r.L^2 ≤ s.v i := by
  apply le_trans _ (hr.v_min_strong s i)
  round_pos hr
  have a := hr.one_le_L
  have b := hr.one_le_N
  powerlog a b ⊢
  linear_combination 2*a+b

lemma v_max (i : WithBot ι) : s.v i ≤ r.L / r.N := by
  cases i with
  | coe i => exact hr.v_coe_hi s i
  | bot =>
    round_pos hr
    refine (hr.v_bot_hi s).trans ?_
    have a := hr.L_N
    have b := hr.one_le_L
    powerlog a b ⊢
    linear_combination 3*a + 294*b

lemma v_le (i : WithBot ι) : s.v i ≤ r.ε^2 := by
  refine (hr.v_max s i).trans ?_
  round_pos hr
  have : (0:ℝ) < r.k := by exact_mod_cast r.k_pos
  unfold ε
  have a := hr.L_N
  have b := hr.k_L
  have c := hr.one_le_L
  powerlog a b c ⊢
  linear_combination a+2*b+97*c

lemma h_mul : s.h * (2 * s.ℓ) ≤ r.W := by
  stage_pos hr s
  have a := hr.h_hi s
  have b := hr.ℓ_hi s
  have c := hr.W_lo
  have d := hr.L_N
  have e := hr.two_le_L
  have f := hr.one_le_L
  powerlog a b c d e f ⊢
  linear_combination a+b+c+7*d/2+e+348*f

lemma ℓ_small : 2 * s.ℓ ≤ 1/2 := by
  stage_pos hr s
  have a := hr.ℓ_hi s
  have b := hr.L_N
  have c := hr.two_le_L
  have d := hr.one_le_L
  powerlog a b c d ⊢
  linear_combination a+3*b/2+2*c+148*d

omit hr in
lemma V_eq : s.V = s.v ⊥ * ∏ i : ι, s.v i :=
  by rw [Stage.V]; exact Fintype.prod_option (α := ι) s.v

lemma V_lo : 1/(r.N:ℝ)^(r.D+3) ≤ s.V := by
  round_pos hr
  rw [V_eq]
  calc
    _ = (1/(r.N:ℝ)^4) * ∏ _i : ι, (1/(r.N:ℝ)) := by
      rw [prod_const, card_univ, D, Nat.card_eq_fintype_card]
      powerlog
      ring
    _ ≤ _ := mul_le_mul (hr.v_bot_lo s)
      (prod_le_prod₀ (by intros; positivity) (fun i _ ↦ hr.v_coe_lo s i))
      (prod_nonneg (by intros; positivity)) (hr.v_pos s ⊥).le

lemma m_lo : 1/(r.N:ℝ)^(r.D+3) / r.L ≤ s.m := by
  stage_pos hr s
  unfold Stage.m
  have : (0:ℝ) < (r.D+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have a := hr.V_lo s
  have b := hr.fact
  powerlog a b ⊢
  linear_combination a+b

lemma T_eq : s.T = (r.N:ℝ)^(100*r.D) := by
  stage_pos hr s
  rw [Stage.T,s.Λ_def]
  powerlog
  linear_combination

lemma V_hi : s.V ≤ r.L^(r.D+6) / (r.N:ℝ)^(r.D+3) := by
  round_pos hr
  rw [V_eq]
  calc
    _ ≤ (r.L^7/(r.N:ℝ)^4) * ∏ _i : ι, (r.L/(r.N:ℝ)) :=
      mul_le_mul (hr.v_bot_hi s)
        (prod_le_prod₀ (fun (i : ι) _ ↦ (hr.v_pos s i).le) (fun i _ ↦ hr.v_coe_hi s i))
        (prod_nonneg (fun (i : ι) _ ↦ (hr.v_pos s i).le)) (by positivity)
    _ = _ := by
      rw [prod_const, card_univ, D, Nat.card_eq_fintype_card]
      powerlog
      ring

lemma Λ_rate : s.Λ^2 / s.T^2 * (r.N:ℝ)^(r.D+3) ∈ Set.Icc (1/r.L) (r.L^(r.D+7)) := by
  stage_pos hr s
  rw [Stage.T]
  have b := hr.σ_sq s
  constructor
  · have a := hr.m_lo s
    have c : 2 ≤ (r.D:ℝ)+2 := le_add_of_nonneg_left (by positivity)
    powerlog a b c ⊢
    linarith only [a,b,c]
  · have a : s.m ≤ s.V := by
      rw [Stage.m]
      exact div_le_self (hr.V_pos s).le (by exact_mod_cast Nat.factorial_pos _)
    have c := hr.V_hi s
    have d := hr.D_up
    have t : (1:ℝ) ≤ 2 := by norm_num
    powerlog a b c d t ⊢
    linarith only [a,b,c,d,t]

lemma Λ_ge : (r.N:ℝ)^(97*r.D) ≤ s.Λ := by
  stage_pos hr s
  have a := (hr.Λ_rate s).1
  have b := hr.T_eq s
  have d := hr.L_N
  have e := hr.one_le_L
  have f : (r.N:ℝ) ≤ (r.N:ℝ)^r.D := le_self_pow₀ hr.one_le_N (Nat.ne_of_gt hr.D_lo)
  powerlog a b d e f ⊢
  linarith only [a,b,d,e,f]

lemma Λ_ten : (r.N:ℝ)^10 ≤ s.Λ :=
  (pow_le_pow_right₀ hr.one_le_N (by have := hr.D_lo; omega)).trans (hr.Λ_ge s)

lemma T_sq : s.T^2 = (r.N:ℝ)^(200*r.D) := by
  rw [hr.T_eq,← pow_mul]
  ring_nf

lemma T_ge : (r.N:ℝ)^(99*r.D) ≤ s.T := by
  rw [hr.T_eq]
  exact pow_le_pow_right₀ hr.one_le_N (by omega)

lemma T_ten : (r.N:ℝ)^10 ≤ s.T :=
  (pow_le_pow_right₀ hr.one_le_N (by have := hr.D_lo; omega)).trans (hr.T_ge s)

lemma T_one : 1 ≤ s.T := (one_le_pow₀ hr.one_le_N).trans (hr.T_ten s)

lemma T_log : log s.T ≤ 100*r.L^2 := by
  have h : s.T ≤ (r.N:ℝ)^(100*r.D) := (hr.T_eq s).le
  apply (log_le_log (hr.T_pos s) h).trans
  rw [log_pow]
  push_cast
  have d : (r.D:ℝ) ≤ r.L := by linarith only [hr.D_up]
  nlinarith only [show log r.N = r.L from rfl, hr.L_pos, d]

lemma M_eq : r.M = ⌈r.L^13⌉₊ * r.N ^ (200*r.D) := by
  rw [r.M_def,max_eq_right]
  have hn : 0 < r.N := by exact_mod_cast hr.N_pos
  have := hr.L_pos
  exact Nat.succ_le_of_lt (by positivity)

lemma M_lo : r.L^13 * s.T^2 ≤ (r.M:ℝ) := by
  rw [hr.M_eq,Nat.cast_mul,Nat.cast_pow,←hr.T_sq s]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

lemma M_hi' : (r.M:ℝ) ≤ r.L^14 * (r.N:ℝ)^(200*r.D) := by
  rw [hr.M_eq,Nat.cast_mul,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ r.L^13 + 1 := (Nat.ceil_lt_add_one (pow_pos hr.L_pos _).le).le
    _ ≤ r.L^13 * 2 := by linarith only [one_le_pow₀ hr.one_le_L (n := 13)]
    _ ≤ r.L^14 := by
      rw [pow_succ _ 13]
      exact mul_le_mul_of_nonneg_left hr.two_le_L (pow_pos hr.L_pos _).le

lemma M_hi : (r.M:ℝ) ≤ r.L^14 * s.T^2 := by
  rw [hr.T_sq]
  exact hr.M_hi'

lemma M_log : log r.M ≤ 200*r.L^2 := by
  apply (log_le_log (by exact_mod_cast r.M_pos) hr.M_hi').trans
  round_pos hr
  powerlog_expand
  change 14 * log r.L + 200 * (r.D:ℝ) * r.L ≤ _
  nlinarith only [log_le_sub_one_of_pos hr.L_pos,hr.D_up,hr.L_pos]

lemma K_eq (i) : s.K i = s.T^2 * (r.D + 2) / (2 * s.v i) := by
  stage_pos hr s
  have := hr.v_pos s i
  have a := hr.σ_sq s
  unfold Stage.K Stage.T
  powerlog a ⊢
  linear_combination -a

lemma v_lo (i : WithBot ι) :
    s.T^2 / r.A i * (r.k:ℝ)^4 ≤ s.v i := by
  round_pos hr
  have : 0 < (r.k:ℝ) := by exact_mod_cast r.k_pos
  rw [hr.T_sq]
  cases i with
  | bot =>
    apply le_trans _ (hr.v_bot_strong s)
    simp only [A, WithBot.recBotCoe_bot, Nat.cast_pow]
    powerlog
    linear_combination
  | coe i =>
    apply le_trans _ (hr.v_coe_strong s i)
    simp only [A, WithBot.recBotCoe_coe, Nat.cast_pow]
    powerlog
    linear_combination

lemma v_hi (i : WithBot ι) :
    s.v i ≤ s.T^2 / r.A i * r.L^7 := by
  stage_pos hr s
  rw [hr.T_sq]
  cases i with
  | bot =>
    refine (hr.v_bot_hi s).trans ?_
    simp only [A, WithBot.recBotCoe_bot, Nat.cast_pow]
    powerlog
    linear_combination
  | coe i =>
    refine (hr.v_coe_hi s i).trans ?_
    simp only [A, WithBot.recBotCoe_coe, Nat.cast_pow]
    have a := hr.one_le_L
    powerlog a ⊢
    linear_combination 6*a

lemma K_lo (i) : r.A i / r.L^22 ≤ s.K i := by
  stage_pos hr s
  rw [hr.K_eq]
  have : (0:ℝ) < r.A i := by exact_mod_cast hr.A_pos i
  have := hr.v_pos s i
  have b := hr.v_hi s i
  have c := hr.one_le_L
  have d : 2 ≤ (r.D:ℝ) + 2 := le_add_of_nonneg_left (by positivity)
  powerlog b c d ⊢
  linear_combination b+15*c+d

lemma K_room (i) : 4 * r.k * s.K i ≤ r.A i := by
  stage_pos hr s
  have := hr.v_pos s i
  have : (0:ℝ) < r.A i := by exact_mod_cast hr.A_pos i
  have : 0 < (r.k:ℝ) := by exact_mod_cast r.k_pos
  rw [hr.K_eq]
  have h : 4 ≤ (r.k:ℝ)^2 := by
    nlinarith only [show 3 ≤ (r.k:ℝ) by exact_mod_cast r.three]
  have a := hr.v_lo s i
  have b : (r.D:ℝ)+2 ≤ (r.k:ℝ) := by exact_mod_cast hr.kD
  have c : 4 ≤ (r.k:ℝ)^2 := h
  have d : (1:ℝ)≤2 := by norm_num
  powerlog a b c d ⊢
  linear_combination a+b+c+d

lemma K_ge_sq (i) : s.T^2 ≤ s.K i := by
  have hv : s.v i ≤ 1 := (hr.v_le s i).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)
  rw [hr.K_eq, le_div_iff₀ (mul_pos (by norm_num) (hr.v_pos s i))]
  gcongr
  linarith only [hv, show (0:ℝ) ≤ r.D from Nat.cast_nonneg _]

lemma K_one (i) : 1 ≤ s.K i :=
  (one_le_pow₀ (hr.T_one s)).trans (hr.K_ge_sq s i)

end Round.Ok
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
