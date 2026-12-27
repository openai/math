module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic

/-!
Numerical budget for the edge collision. All estimates already work for
any stage (P ≥ 10^12). Thermal parameters:
angle β, ratio 1−β, slack δ, length steps, M bound on probe.
Length of sliding window longer still (`spanN`).
Allowance tiny on gate equivariance and normalization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge

variable {k : Knob} (s : Stage k)

def β := s.P ^ (-10 : ℝ)
def ratio := 1 - β s
def δ := s.P ^ (-480 : ℝ)
def steps := s.pow 128
def spanN := s.pow 2000
def tiny := s.P ^ (-1100 : ℝ)
def ρ := s.P ^ (-700 : ℝ)
def M := s.P ^ (2 : ℝ)

lemma β_pos : 0 < β s := by unfold β; positivity
lemma δ_pos : 0 < δ s := by unfold δ; positivity
lemma spanN_pos : 0 < spanN s := s.pow_pos _
lemma tiny_pos : 0 < tiny s := by unfold tiny; positivity
lemma ρ_pos : 0 < ρ s := by unfold ρ; positivity
lemma M_one : 1 ≤ M s := Real.one_le_rpow s.one_lt_P.le (by norm_num)

lemma bigP : 1000000000000 ≤ s.P := by
  have h : k.u ≤ s.base := by
    rw [s.base_eq]
    calc
      _ ≤ k.u ^ 3 := Nat.le_self_pow (by decide) _
      _ ≤ _ := Nat.lt_pow_self s.one_lt_r |>.le
  unfold Stage.P
  exact_mod_cast k.umin.trans h


lemma monoP {a b : ℝ} (h : a ≤ b) : s.P ^ a ≤ s.P ^ b :=
  Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le h

lemma padP {c a b : ℝ} (hc : c ≤ 1000000000000) (h : 1 + a ≤ b) :
    c * s.P ^ a ≤ s.P ^ b := by
  apply le_trans _ (monoP s h)
  rw [Real.rpow_add s.P_pos, Real.rpow_one]
  gcongr
  exact hc.trans (bigP s)

lemma mulP (a : ℝ) : s.P * s.P ^ a = s.P ^ (1+a) := by
  rw [Real.rpow_add s.P_pos,Real.rpow_one]

lemma sqP (a : ℝ) : (s.P ^ a)^2 = s.P ^ (a+a) := by
  rw [sq, Real.rpow_add s.P_pos]

lemma negP {a : ℝ} (h : a ≤ -1) : s.P ^ a ≤ 1 / 100 := by
  rw [le_div_iff₀' (by norm_num), ← Real.rpow_zero s.P]
  exact padP s (by norm_num) (by linarith)

lemma β_lt : β s < 1/2 :=
  lt_of_le_of_lt (negP s (by norm_num)) (by norm_num)

lemma ratio_pos : 0 < ratio s := by unfold ratio; linarith [β_lt s]
lemma ratio_le : ratio s ≤ 1 := sub_le_self _ (β_pos s).le

lemma δ_lt : δ s < 1 :=
  lt_of_le_of_lt (negP s (by norm_num)) (by norm_num)

lemma rho_small : ρ s ≤ 1/100 := negP s (by norm_num)


lemma M_big : 4*s.P ≤ M s := by
  rw [← Real.rpow_one s.P]
  exact padP s (by norm_num) (by norm_num)

lemma slide_error {j} (hj : j ≤ steps s) :
    2*s.P*j/(spanN s : ℝ) ≤ ρ s/4 := by
  apply le_trans (b := 2*s.P*(steps s)/(spanN s:ℝ))
  · have : 0 ≤ (spanN s:ℝ) := by positivity
    gcongr
  unfold steps spanN ρ
  rw [s.cast_pow,s.cast_pow]
  push_cast
  rw [mul_assoc, mulP, mul_div_assoc, ← Real.rpow_sub s.P_pos,
    le_div_iff₀' (by norm_num), ← mul_assoc]
  exact padP s (by norm_num) (by norm_num)

open Real

lemma exp_budget : 4 * exp s.P ≤ ((2:ℝ)^s.m) ^ β s := by
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp,
    log_rpow (by positivity), log_pow, s.cast_m]
  unfold β
  rw [← mul_assoc, ← rpow_add s.P_pos]
  have h : log 4 ≤ 4-1 := log_le_sub_one_of_pos (by norm_num)
  have h' : 1 - 2⁻¹ ≤ log 2 := one_sub_inv_le_log_of_pos (by norm_num)
  calc
    _ ≤ 4*s.P*(1 - 2⁻¹) := by linarith [bigP s]
    _ ≤ _ := by
      gcongr
      rw [show 4*s.P = 4 * s.P ^ (1:ℝ) by rw [rpow_one]]
      exact padP s (by norm_num) (by norm_num)

lemma tail_budget : 2^s.m * M s^2 * ratio s^steps s ≤ s.P ^ (-20:ℝ) := by
  have := ratio_pos s
  unfold M steps
  rw [sqP, ← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_rpow s.P_pos, log_rpow s.P_pos, s.cast_m, s.cast_pow]
  push_cast
  have h : s.P ^ (128:ℝ) * log (ratio s) ≤ -(s.P ^ (128+ -10:ℝ)) := by
    rw [rpow_add s.P_pos, ← mul_neg]
    gcongr
    refine (log_le_sub_one_of_pos this).trans ?_
    unfold ratio β
    linarith
  have a : log s.P ≤ s.P ^ (100:ℝ) := by
    calc
      _ ≤ s.P - 1 := log_le_sub_one_of_pos s.P_pos
      _ ≤ s.P ^ (1:ℝ) := by rw [rpow_one]; linarith
      _ ≤ _ := monoP s (by norm_num)
  have b := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (by positivity : 0 ≤ s.P ^ (100:ℝ))
  have c : 25 * s.P ^ (100:ℝ) ≤ s.P ^ (128+ -10:ℝ) :=
    padP s (by norm_num) (by norm_num)
  linarith

lemma packing_error :
    10^6 * (β s^2 + M s*(steps s+1)*√(δ s) + 2^s.m * M s^2 * ratio s^steps s)
      ≤ (s.P ^ (-9:ℝ))^2 := by
  have a : β s^2 ≤ s.P ^ (-20:ℝ) := by
    rw [β,sqP]
    exact monoP s (by norm_num)
  have b : M s*(steps s+1)*√(δ s) ≤ s.P ^ (-20:ℝ) := by
    rw [M, steps, s.cast_pow, δ, sqrt_eq_rpow, ← rpow_mul s.P_pos.le]
    push_cast
    calc
      _ ≤ s.P ^ (2:ℝ) * (2 * s.P ^ (128:ℝ)) * s.P ^ (-480*(1/2):ℝ) := by
        gcongr
        linarith [one_le_rpow s.one_lt_P.le (by norm_num : (0:ℝ) ≤ 128)]
      _ ≤ _ := by
        rw [mul_left_comm _ 2, mul_assoc, ← rpow_add s.P_pos, ← rpow_add s.P_pos]
        exact padP s (by norm_num) (by norm_num)
  have c := tail_budget s
  apply le_trans (b := 3000000 * s.P ^ (-20:ℝ))
  · linarith
  rw [sqP]
  exact padP s (by norm_num) (by norm_num)

lemma tiny_small : tiny s ≤ δ s / 100 := by
  rw [le_div_iff₀' (by norm_num)]
  exact padP s (by norm_num) (by norm_num)

lemma tiny_sq : (s.P+s.P)*tiny s ≤ (δ s / 100)^2 := by
  rw [← two_mul, tiny, mul_assoc, mulP, δ, div_pow,
    le_div_iff₀' (by norm_num), ← mul_assoc, sqP]
  exact padP s (by norm_num) (by norm_num)

lemma rho_slack : ρ s ≤ δ s / 100 := by
  rw [le_div_iff₀' (by norm_num)]
  exact padP s (by norm_num) (by norm_num)

lemma probe_slack : (4*ρ s)*(2*M s) ≤ δ s/10 := by
  rw [le_div_iff₀' (by norm_num), ρ, M, mul_mul_mul_comm 4 _ 2,
    ← mul_assoc, ← rpow_add s.P_pos]
  exact padP s (by norm_num) (by norm_num)

lemma unit_sq {d : ℝ} (h : |d-1| ≤ δ s / 10) :
    1 - δ s ≤ d^2 ∧ d^2 ≤ 1 + δ s := by
  rw [abs_le] at h
  constructor <;> nlinarith [δ_pos s, δ_lt s]

lemma multiply_error {c : ℝ} (hc : c ≤ s.P) :
    c * (s.P ^ (-9:ℝ) + 4*ρ s + 4*tiny s) ≤ s.P ^ (-7:ℝ) := by
  have a : ρ s ≤ s.P ^ (-9:ℝ) := monoP s (by norm_num)
  have b : tiny s ≤ s.P ^ (-9:ℝ) := monoP s (by norm_num)

  calc
    _ ≤ s.P * (9 * s.P ^ (-9:ℝ)) := by
      have := ρ_pos s
      have := tiny_pos s
      exact mul_le_mul hc (by linarith) (by positivity) s.P_pos.le
    _ ≤ _ := by
      rw [mul_left_comm, mulP]
      exact padP s (by norm_num) (by norm_num)

/-- Allowed absolute move scale. -/
structure Small (u : ℝ) : Prop where
  pos : 0 < u
  fine : u ≤ ρ s/4
  tiny : 1/β s * u * (M s)^3 ≤ δ s/4

open Filter Topology

lemma small_moves :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∀ c, 0 < c → c ≤ 1 → Small s (t*c) := by
  have h := (show Continuous (fun t : ℝ => 1/β s * t * (M s)^3) by
    fun_prop).continuousAt (x := 0)
  have hr := ρ_pos s
  have hd := δ_pos s
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show 0 < ρ s/4 by positivity)),
    (h.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds
      (show 1/β s * 0 * (M s)^3 < δ s/4 by simpa using (by positivity : 0 < δ s/4)))]
    with t (ht : 0 < t) (ht' : t ≤ _) ht''
  refine ⟨ht, fun c hc hc' => ?_⟩
  have tc := mul_le_of_le_one_right ht.le hc'
  refine ⟨mul_pos ht hc, tc.trans ht', le_trans ?_ ht''⟩
  have hb := β_pos s
  have hm : 0 < M s := lt_of_lt_of_le zero_lt_one (M_one s)
  gcongr


lemma a_bounds : 1 ≤ 1 / β s ∧
    1 ≤ |-1 / ratio s| ∧ |-1 / ratio s| ≤ 1 / β s := by
  rw [abs_div, abs_of_pos (ratio_pos s), abs_neg, abs_one,
    le_div_iff₀ (β_pos s), one_mul, le_div_iff₀ (ratio_pos s), one_mul]
  refine ⟨by linarith [β_lt s], ratio_le s, one_div_le_one_div_of_le (β_pos s) ?_⟩
  rw [ratio]
  linarith [β_lt s]

variable {s} {u : ℝ}

lemma Small.rounding (h : Small s u) : u^2 ≤ ρ s/4 := by
  have : u ≤ 1 := h.fine.trans (by linarith [rho_small s])
  rw [sq]
  exact (mul_le_of_le_one_right h.pos.le this).trans h.fine

private lemma cubic_aux {x : ℝ} (hx : |x| ≤ 1) :
    |exp x - (1 + x + x^2/2)| ≤ |x|^3 := by
  have h := exp_bound hx (n := 3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

lemma Small.cubic {t x : ℝ} (h : Small s u) (ht : |t| ≤ 1/β s * u)
    (hx : |x| ≤ M s) :
    |exp (t*x) - (1 + t*x + t^2 * (x^2/2))| ≤ t^2 * (δ s/4) := by
  have hM := M_one s
  have k : |t| * M s^3 ≤ δ s/4 := by
    refine le_trans ?_ h.tiny
    gcongr

  have : |t*x| ≤ 1 := by
    rw [abs_mul]
    refine le_trans ?_ (k.trans (by linarith [δ_lt s]))
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hx.trans (le_self_pow₀ hM (by decide))
  rw [← mul_div_assoc, ← mul_pow]
  refine (cubic_aux this).trans ?_
  rw [abs_mul,mul_pow, pow_succ |t| 2, sq_abs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ k
  gcongr

lemma Small.upper (h : Small s u) {x : ℝ} (hx : |x| ≤ M s) :
    exp (u*x) ≤ 1 + u*x + u^2 * (x^2/2) + u^2 * (δ s/4) := by
  have := (abs_le.mp (h.cubic (t := u) (by
    rw [abs_of_pos h.pos]
    exact le_mul_of_one_le_left h.pos.le (a_bounds s).1) hx)).2
  linarith

lemma Small.lower (h : Small s u) {x a : ℝ} (hx : |x| ≤ M s)
    (ha : |a| ≤ 1/β s) :
    1 + a*u*x + (a*u)^2 * (x^2/2) - (a*u)^2 * (δ s/4) ≤ exp (a*u*x) := by
  have := (abs_le.mp (h.cubic (t := a*u) (by
    rw [abs_mul, abs_of_pos h.pos]
    exact mul_le_mul_of_nonneg_right ha h.pos.le) hx)).1
  linarith


lemma Small.lower_trace (h : Small s u) {a A T v w : ℝ} (ha : 1 ≤ |a|)
    (hT : |A - T| ≤ u^2) (hv : v - w ≤ δ s) :
    1 + a*u*A + (a*u)^2 * (v/2 - δ s) ≤
      1 + a*u*T + (a*u)^2 * (w/2) - (a*u)^2 * (δ s/4) := by
  have : a*u*(A-T) ≤ (a*u)^2 * (δ s/4) := by
    refine (le_abs_self _).trans ?_
    have up := h.pos
    have us : u ≤ δ s/4 :=
      h.fine.trans (by linarith [rho_slack s, δ_pos s])
    rw [abs_mul, abs_mul, abs_of_pos up]
    calc
      _ ≤ |a| * u * u^2 := by gcongr
      _ = |a| * u^2 * u := by ring
      _ ≤ |a|^2 * u^2 * (δ s/4) := by
        gcongr
        exact le_self_pow₀ ha (by decide)
      _ = _ := by rw [sq_abs, mul_pow]
  linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (a*u))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge
