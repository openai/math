module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Extract


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Finset Filter Real Game
open BSDSpec.FP (ulp)

def limit (H : ℕ) := H^2 / 10000

variable {H N : ℕ}

lemma le_limit : N ≤ limit H ↔ 10000 * N ≤ H^2 := by unfold limit; omega

lemma limit_le : limit H ≤ H^2 := Nat.div_le_self _ _

lemma far_far (hl : N ≤ limit H) {j : ℕ} (hj : j < J H) : Far H N (far H N j) :=
  ⟨le_limit.mp hl,rfl, far_im H N hj⟩

lemma limit_log (h : 200 ≤ H) :
    2 ≤ limit H ∧ 2 * log H - 15 ≤ log (limit H) := by
  have hlo : 2 ≤ limit H := le_limit.mpr (by nlinarith)
  refine ⟨hlo, ?_⟩
  have hn : (0:ℝ) < limit H := by exact_mod_cast (by omega : 0 < limit H)
  have hp : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hb : H^2 ≤ 2^15 * limit H := by unfold limit at *; omega
  have a := log_le_log (sq_pos_of_pos hp)
    (by exact_mod_cast hb : (H:ℝ)^2 ≤ 2^15 * limit H)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at a
  norm_num at a
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]


namespace Scale
variable (s : Scale H N)
include s

lemma ulp_cost : ulp (H^2) ≤ Real.exp (-1.1 * H * Real.log H) := by
  rw [ulp, ← Real.log_le_log_iff (by positivity) (by positivity), log_inv, log_pow, log_exp,
    Nat.cast_pow]
  have hh := mul_le_mul_of_nonneg_left s.slow s.posH.le
  linarith [mul_le_mul_of_nonneg_left log_two_bound (sq_nonneg (H:ℝ)), sq_nonneg (H:ℝ)]

lemma ulp_static : ulp (H^2) ≤ static H :=
  s.ulp_cost.trans (Real.exp_le_exp.mpr (by
    exact mul_le_mul_of_nonneg_right (by linarith [s.big]) (Real.log_natCast_nonneg H)))

lemma ulp_pay : ulp (H^2) ≤ 1/(H:ℝ)^40 := by
  have hp := s.posH
  apply s.ulp_cost.trans
  rw [← Real.log_le_log_iff (by positivity) (by positivity), one_div, log_inv, log_pow,
    log_exp, ← neg_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num; linarith [s.big]) (Real.log_natCast_nonneg H)

lemma within_one_over : 1/(2:ℝ)^(H^2) ≤ 1 / H := by
  have hp := s.posH
  rw [one_div, ← ulp]
  exact s.ulp_pay.trans (one_div_le_one_div_of_le hp
    (by simpa using pow_le_pow_right₀ s.oneH (show 1 ≤ 40 by decide)))

end Scale

lemma final_fee (s : Scale H (limit H)) : 8 * H * fee H (limit H) ≤ error H := by
  have hp := s.posH
  rw [error, fee, ← Real.log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_exp, log_pow,
    show 4 / (3 * √3) = 2 * κ by rw [κ]; ring]
  have h : 200 ≤ H := by exact_mod_cast (show (200:ℝ) ≤ H by linarith [s.big])
  have hh := mul_le_mul_of_nonneg_left (limit_log h).2
    (mul_nonneg (show 0 ≤ κ by linarith [κ_bounds.1]) hp.le)
  norm_num
  linarith [s.log, s.slow, Real.log_le_log (by norm_num)
    (show (8:ℝ) ≤ H by linarith [s.big]),
    mul_le_mul_of_nonneg_right κ_bounds.2 hp.le]

variable {T : Target} {v g : ℂ → ℂ} {o : Obs} {r : ℝ} {z q a : ℂ}

lemma Scale.delivery (s : Scale H (limit H))
    (c : Charter T H g r)
    (hz : ‖z‖ ≤ r) (hq : ‖q - z‖ ≤ ulp (H^2)) {p : ℂ → ℂ}
    (hp : ∀ w, ‖w‖ ≤ 2*r → ‖p w - g w‖ ≤ 6 * H * fee H (limit H))
    (ha : ‖a - p q‖ ≤ ulp (H^2)) :
    ‖a - g z‖ ≤ error H := by
  have i : ‖q‖ ≤ 2*r := by
    have h : ulp (H^2) ≤ r :=
      (by simpa [ulp] using s.within_one_over : ulp (H^2) ≤ 1 / H).trans
        ((div_le_iff₀' s.posH).mpr c.wide)
    linarith [norm_le_norm_sub_add q z]
  have d := c.lip (show ‖q‖ ≤ 3*r by linarith [c.pos])
    (show ‖z‖ ≤ 3*r by linarith [c.pos])
  have h := s.ulp_static.trans s.static_fee
  apply le_trans _ (final_fee s)
  linarith [norm_sub_le_norm_sub_add_norm_sub a (g q) (g z),
    norm_sub_le_norm_sub_add_norm_sub a (p q) (g q), hp q i,
    mul_le_mul_of_nonneg_left (hq.trans h) s.posH.le,
    mul_le_mul_of_nonneg_right s.oneH (fee_nonneg H (limit H))]

def mean (H : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (J H), f j) / J H

lemma mean_close {f l : ℕ → ℝ} {C : ℝ} (h : ∀ j < J H, |f j - l j| ≤ C) :
    |mean H f - mean H l| ≤ C := by
  have hJ : (0:ℝ) < J H := by exact_mod_cast J_pos _
  rw [mean, mean, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hJ, div_le_iff₀' hJ]
  exact (abs_sum_le_sum_abs ..).trans
    (by simpa using sum_le_sum (s := range _) (fun j hj => h j (mem_range.mp hj)))

private lemma debt_b (T : Target) (hp : IsPrimePow N) :
    debt (tr T) N N - weightN N * b T N N = (tr T N:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hp.pos
  have ebe : log (base N) = baseLog N := by
    obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff N).mp hp
    rw [baseLog, base_pow hp' hk, max_eq_right hp'.two_le]
  have e : 0 < baseLog N := by linarith [baseLog_ge N]
  rw [weightN, b, ebe]
  field_simp
  ring

lemma charge_bound (h : OpenHeight T H) (s : Scale H N) :
    charge T H N ≤ 1/8 := by
  have p : 0 < 200 * log H := by linarith [s.logH]
  have a : (H:ℝ) / (200 * log H) ≤ √((far H N 0).re) := by
    apply le_sqrt_of_sq_le
    refine le_trans ?_ (le_max_right _ _)
    change _ ≤ (H:ℝ)^2 / (10000 * bits H)
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith [bits_ge H])
      (by nlinarith [s.small,s.logH])
  rw [charge, div_le_iff₀ ((div_pos s.posH p).trans_le a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 1/8))
  rw [← mul_div_assoc, le_div_iff₀ p]
  linarith [h.size,s.posH]

lemma benchmark_close (T : Target) (s : Scale H N) (hp : IsPrimePow N) (hl : N ≤ limit H) :
    |mean H (fun j => benchmark T N (far H N j)) - tr T N| ≤ charge T H N := by
  have hJ : (0:ℝ) < J H := by exact_mod_cast J_pos _
  let y j := Q T N (far H N j) * boost N (far H N j)
  have i : ‖(∑ j ∈ range (J H), y j) / J H - b T N N‖ ≤ charge T H N / 2 / N :=
    extract T s (by linarith [(far_far hl (J_pos H)).high s, s.big])
  have a := (Complex.abs_re_le_norm _).trans i
  rw [Complex.sub_re, Complex.ofReal_re, Complex.div_natCast_re, Complex.re_sum] at a
  have e : mean H (fun j => benchmark T N (far H N j)) =
      debt (tr T) N N - weightN N * mean H (fun j => (y j).re) := by
    unfold mean benchmark y
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [e, ← debt_b T hp, abs_sub_comm, sub_sub_sub_cancel_left,
    ← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg _)]
  have hn : (0:ℝ) < N := by exact_mod_cast hp.pos
  exact (mul_le_mul (weight_le _) a (abs_nonneg _) (by positivity)).trans
    (le_of_eq (by field_simp))

def familyValue (H k : ℕ) (A : ℕ → Table) : ℝ :=
  mean H (fun j => level H (2*k) (A j))

lemma family_max_min (H k : ℕ) (A : ℕ → Table) :
    MaxMin {x : ℕ → Action | ∀ j, x j ∈ Box H}
      (fun x y => mean H (fun j => pay (2*k) (A j) (x j) (y j)))
      (familyValue H k A) :=
  MaxMin.average (fun j => level_value H (2*k) (A j)) (J H)

def tables (t : ℕ → ℤ) (H N k : ℕ) (v : ℂ → ℂ) (o : Obs) (j : ℕ) :=
  program t H N (2*k) v (far H N j) o

def Approximate (H : ℕ) (A B : ℕ → Table) : Prop :=
  ∀ j < J H, (∀ i l, B j i l = B j l i) ∧
    ∀ i l, ‖B j i l - A j i l‖ ≤ ulp (H^2)

def solution (H k : ℕ) (B : ℕ → Table) :=
  mean H (fun j => solve H (2*k) (B j))

variable {t : ℕ → ℤ} {k : ℕ} {B : ℕ → Table}

theorem Ready.value_close (s : Ready T H N v)
    (hl : N ≤ limit H)
    (hk : k ≤ slots H) (ho : Received T H k o)
    (ht : ∀ m < N, t m = tr T m) :
    |familyValue H k (tables t H N k v o) -
      mean H (fun j => benchmark T N (far H N j))| ≤ 1 / (H:ℝ)^32 :=
  mean_close (fun _ hj => (s.decode_ok (far_far hl hj) ht ho hk).1)

theorem Ready.solution_close (s : Ready T H N v)
    (hl : N ≤ limit H)
    (hk : k ≤ slots H) (ho : Received T H k o)
    (ht : ∀ m < N, t m = tr T m)
    (hb : Approximate H (tables t H N k v o) B) :
    |solution H k B - familyValue H k (tables t H N k v o)| ≤ 1 / (H:ℝ)^12 :=
  mean_close (fun j hj => (s.decode_ok (far_far hl hj) ht ho hk).2 (B j)
    (hb j hj).1 (fun i l => ((hb j hj).2 i l).trans s.ulp_pay))

lemma OpenHeight.accurate (h : OpenHeight T H) (hp : IsPrimePow N)
    (hl : N ≤ limit H) (st : Stage H N v)
    (hk : k ≤ slots H) (ho : Received T H k o)
    (ht : ∀ m < N, t m = tr T m)
    (hb : Approximate H (tables t H N k v o) B) : round (solution H k B) = tr T N := by
  have s := h.ready st
  have a := s.solution_close hl hk ho ht hb
  have b := s.value_close hl hk ho ht
  have d := (benchmark_close T st.toScale hp hl).trans (charge_bound h st.toScale)
  have e (m : ℕ) (hm : 1 ≤ m) : 1 / (H:ℝ)^m ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact (show (8:ℝ) ≤ H^1 by rw [pow_one]; linarith [s.big]).trans
      (pow_le_pow_right₀ s.oneH hm)
  rcases abs_le.mp (a.trans (e _ (by decide))) with ⟨_,_⟩
  rcases abs_le.mp (b.trans (e _ (by decide))) with ⟨_,_⟩
  rw [abs_le] at d
  rw [round_eq_iff]
  constructor <;> linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
