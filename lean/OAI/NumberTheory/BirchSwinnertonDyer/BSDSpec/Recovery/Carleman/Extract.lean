module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Outline

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Correct
import Mathlib.Analysis.PSeries


noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
namespace BSDSpec.Recovery.Carleman

def J (H : ℕ) : ℕ := 100 * (Nat.log 2 H + 1)

def far (H N k : ℕ) : ℂ :=
  ⟨max (N:ℝ) ((H:ℝ)^2 / (10000 * (Nat.log 2 H + 1 : ℝ))),
   Real.pi * N * (2 * (k:ℝ) / J H - 1)⟩

lemma J_pos (H : ℕ) : 0 < J H := by unfold J; positivity

end BSDSpec.Recovery.Carleman
end

namespace BSDSpec.Recovery.Carleman
open Set Filter Topology Real
namespace ExtractAux
variable {H N k : ℕ}

-- Far points: common abscissa x; imaginary part N*y.
def x (H N : ℕ) : ℝ := (far H N 0).re
def y (H j : ℕ) : ℝ := π * (2 * (j:ℝ) / J H - 1)

lemma x_ge (H N : ℕ) : (N:ℝ) ≤ x H N := le_max_left _ _

lemma y_le {j : ℕ} (hj : j < J H) : |y H j| ≤ π := by
  have hp : 0 < (J H : ℝ) := by exact_mod_cast J_pos H
  have h : (j:ℝ) < J H := by exact_mod_cast hj
  unfold y
  rw [abs_mul, abs_of_pos pi_pos]
  refine mul_le_of_le_one_right pi_pos.le (abs_le.mpr ⟨?_, ?_⟩)
  · rw [le_sub_iff_add_le]
    simp
    positivity
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith

lemma im_far (H N j : ℕ) : (far H N j).im = N * y H j := by
  simp only [far, y]
  ring

-- Fourier average at vertical frequency ξ.
def cis (u : ℝ) : ℂ := Complex.exp (Complex.I * u)

def avg (H : ℕ) (ξ : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (J H), cis (-y H j * ξ)) / J H

lemma norm_cis (u : ℝ) : ‖cis u‖ = 1 := by simp [cis, Complex.norm_exp]

lemma cis_lip (u v : ℝ) : ‖cis u - cis v‖ ≤ |u - v| := by
  have e : cis u - cis v = (cis (u-v) - 1) * cis v := by
    simp only [cis, sub_mul, ← Complex.exp_add, ← mul_add,
      ← Complex.ofReal_add, sub_add_cancel, one_mul]
  rw [e, norm_mul, norm_cis, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma norm_sum_div {f : ℕ → ℂ} {B : ℝ} (h : ∀ j < J H, ‖f j‖ ≤ B) :
    ‖(∑ j ∈ Finset.range (J H), f j) / J H‖ ≤ B := by
  have : 0 < (J H : ℝ) := by exact_mod_cast J_pos H
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ this, mul_comm]
  simpa using norm_sum_le_of_le (Finset.range (J H))
    (fun j hj => h j (Finset.mem_range.mp hj))

lemma avg_le (H : ℕ) (ξ : ℝ) : ‖avg H ξ‖ ≤ 1 :=
  norm_sum_div (fun _ _ => (norm_cis _).le)

lemma avg_lip (H : ℕ) (ξ η : ℝ) : ‖avg H ξ - avg H η‖ ≤ 4 * |ξ - η| := by
  rw [avg, avg, ← sub_div, ← Finset.sum_sub_distrib]
  apply norm_sum_div
  intro j hj
  refine (cis_lip ..).trans ?_
  rw [← mul_sub, abs_mul, abs_neg]
  gcongr
  exact (y_le hj).trans pi_le_four

lemma avg_cancel (hk : 0 < k) (hk' : k < J H) : avg H k = 0 := by
  let p : ℂ := 2 * π * Complex.I
  let u : ℝ := -(k:ℝ) / J H
  have hJ : 0 < (J H : ℝ) := by exact_mod_cast J_pos H
  have hp : p ≠ 0 := mul_ne_zero (by exact_mod_cast (show 2 * π ≠ 0 by positivity))
      Complex.I_ne_zero
  have h : Complex.exp (u * p) ≠ 1 := by
    rw [Ne, Complex.exp_eq_one_iff]
    rintro ⟨i, hi⟩
    have hu : u = i := by exact_mod_cast mul_right_cancel₀ hp hi
    have hi : (i:ℝ) ∈ Set.Ioo (-1) 0 := by
      rw [← hu]
      refine ⟨(lt_div_iff₀ hJ).mpr ?_, (div_lt_iff₀ hJ).mpr ?_⟩
      · rw [neg_one_mul, neg_lt_neg_iff]
        exact_mod_cast hk'
      · rw [zero_mul, neg_lt_zero]
        positivity
    have hi₁ : -1 < i := by exact_mod_cast hi.1
    have hi₂ : i < 0 := by exact_mod_cast hi.2
    omega
  have hpow : Complex.exp (u * p) ^ (J H) = 1 := by
    rw [← Complex.exp_nat_mul, ← mul_assoc, Complex.exp_eq_one_iff]
    refine ⟨-(k:ℤ), ?_⟩
    have e : (J H : ℂ) * u = -(k:ℂ) := by
      exact_mod_cast (show (J H : ℝ) * u = -(k:ℝ) from mul_div_cancel₀ _ hJ.ne')
    rw [e, Int.cast_neg, Int.cast_natCast]
  have term (j : ℕ) :
      cis (-y H j * k) = cis (π * k) * Complex.exp (u * p) ^ j := by
    rw [cis, cis, ← Complex.exp_nat_mul, ← Complex.exp_add]
    apply congrArg
    dsimp [u, p, y]
    push_cast
    ring
  simp_rw [avg, term]
  rw [← Finset.mul_sum, geom_sum_eq h, hpow,
    sub_self, zero_div, mul_zero, zero_div]

-- log frequency t = log(1 + k/N)
def t (N k : ℕ) : ℝ := log (1 + k/N)

lemma t_eq (hN : 0 < N) (k : ℕ) : t N k = log (N+k) - log N := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [t, ← log_div (by positivity) hn, add_div, div_self hn]

lemma t_nonneg (N k : ℕ) : 0 ≤ t N k :=
  log_nonneg (le_add_of_nonneg_right (by positivity))

lemma t_lower (hN : 0 < N) (k : ℕ) : (k:ℝ) ≤ (N+k) * t N k := by
  have hn : 0 < (N:ℝ) := by positivity
  have e : (1 + (k:ℝ)/N)⁻¹ = N/(N+k) := by field_simp
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  calc
    _ = 1 - (1 + (k:ℝ)/N)⁻¹ := by rw [e]; field_simp; ring
    _ ≤ _ := one_sub_inv_le_log_of_pos (by positivity)

lemma t_upper (hN : 0 < N) (k : ℕ) : t N k * N ≤ k := by
  rw [← le_div_iff₀ (by positivity)]
  simpa [t] using log_le_sub_one_of_pos (show 0 < 1 + (k:ℝ)/N by positivity)

-- Split real decay in three pieces D. Allocate one to summability,
-- one to the resonance tail and one to smallness.
def D (H N k : ℕ) : ℝ := exp (-(x H N * t N k / 3))

lemma D_pos (H N k : ℕ) : 0 < D H N k := exp_pos _

lemma D_one (H N k : ℕ) : D H N k ≤ 1 := by
  have : 0 ≤ x H N := (Nat.cast_nonneg N).trans (x_ge H N)
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg this (t_nonneg ..))
    (by positivity)))

-- Summable majorant after losing k².
lemma D_tail (hN : 0 < N) (hk : 0 < k) (hx : 12 ≤ x H N) :
    D H N k ≤ 12^4 / (k:ℝ)^4 := by
  rw [D, exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have e : x H N * t N k / 3 = ((4:ℕ):ℝ) * (t N k * (x H N / 12)) := by push_cast; ring
  rw [e, exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [t, ← rpow_def_of_pos (by positivity)]
  have bern := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ (k:ℝ)/N from (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity))
    (show 1 ≤ x H N / 12 by linarith)
  have h : (k:ℝ) ≤ x H N * ((k:ℝ)/N) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact x_ge ..
  linarith

lemma D_res (hN : 0 < N) (hNH : N ≤ H^2) (hkJ : J H ≤ k) (hkN : k ≤ N) :
    D H N k * N ≤ 1 := by
  rw [D, exp_neg, inv_mul_le_iff₀ (by positivity), mul_one]
  calc
    (N:ℝ) ≤ (2 ^ (Nat.log 2 H + 1)) ^ 2 := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) H
      exact_mod_cast hNH.trans (Nat.pow_le_pow_left this.le 2)
    _ ≤ (exp 1 ^ (Nat.log 2 H + 1)) ^ 2 := by
      gcongr
      linarith [add_one_le_exp (1:ℝ)]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul]
      push_cast
      apply exp_le_exp.mpr
      have hj : 100 * ((Nat.log 2 H : ℝ) + 1) ≤ k := by exact_mod_cast hkJ
      have ha : (N:ℝ) + k ≤ 2 * x H N := by
        have : (k:ℝ) ≤ N := by exact_mod_cast hkN
        linarith [x_ge H N]
      have hb : (k:ℝ) ≤ 2 * x H N * t N k :=
        (t_lower hN k).trans (mul_le_mul_of_nonneg_right ha (t_nonneg ..))
      linarith

lemma ripple (hN : 0 < N) (hk : 0 < k) (hNH : N ≤ H^2) :
    ‖avg H (t N k * N)‖ * (D H N k * N) ≤ 4 * (k:ℝ)^2 := by
  have dn : D H N k * (N:ℝ) ≤ N := mul_le_of_le_one_left (by positivity) (D_one ..)
  by_cases h : k < J H
  · have ha := avg_lip H (t N k * N) k
    rw [avg_cancel hk h, sub_zero, abs_of_nonpos (sub_nonpos.mpr (t_upper hN k))] at ha
    have h₁ := mul_le_mul_of_nonneg_left (t_lower hN k) (Nat.cast_nonneg (α := ℝ) N)
    have h₂ := mul_le_mul_of_nonneg_right (t_upper hN k) (Nat.cast_nonneg (α := ℝ) k)
    calc
      _ ≤ ‖avg H (t N k * N)‖ * N := by gcongr
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg N)]
  · have dh : 0 ≤ D H N k * (N:ℝ) :=
      mul_nonneg (D_pos ..).le (by positivity)
    refine (mul_le_of_le_one_left dh (avg_le ..)).trans ?_
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    by_cases hh : k ≤ N
    · refine (D_res hN hNH (not_lt.mp h) hh).trans ?_
      nlinarith
    · refine dn.trans ?_
      have : (N:ℝ) ≤ k := by exact_mod_cast (not_le.mp hh).le
      nlinarith

-- Split the last third of the decay to absorb log(m/N) and √(x/m).
lemma small (T : Target) (s : Scale H N) (hx : 12 ≤ x H N) (hk : 0 < k) :
    |b T N (N+k)| * D H N k ≤
      68 * amp T * log H / √(x H N) := by
  let m : ℝ := ((N+k : ℕ) : ℝ)
  have hN : 0 < N := lt_of_lt_of_le (by decide) s.lo
  have hm : 0 < m := by unfold m; positivity
  have hx0 : 0 < x H N := by linarith
  let y := x H N * t N k / 6
  have ht : t N k ≤ y := by unfold y; nlinarith [t_nonneg N k]
  have hl : log m ≤ 2 * log H * exp y := by
    have a : t N k = log m - log N := by simpa [m] using t_eq hN k
    linarith [t_nonneg N k, s.log, mul_le_mul_of_nonneg_left (add_one_le_exp y) (log_natCast_nonneg H),
      mul_le_mul_of_nonneg_right s.logH ((t_nonneg ..).trans ht)]
  have hd : √(x H N) ≤ 2 * √m * exp y := by
    have h : 1 ≤ m * t N k :=
      (show (1:ℝ) ≤ k by exact_mod_cast hk).trans (by simpa [m] using t_lower hN k)
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, sq_sqrt hm.le, sq (exp y), ← exp_add]
    have l := mul_le_mul_of_nonneg_left (add_one_le_exp (y+y)) hm.le
    unfold y at l ⊢
    linarith [mul_le_mul_of_nonneg_left h hx0.le]
  refine (mul_le_mul_of_nonneg_right (b_bound T N (N+k)) (D_pos ..).le).trans ?_
  change 17 * amp T * log m / √m * exp (-(x H N * t N k / 3)) ≤ _
  rw [show x H N * t N k / 3 = y+y by unfold y; ring, exp_neg, exp_add,
    ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have a := amp_pos T
  have b := log_natCast_nonneg H
  calc
    _ ≤ 17 * amp T * (2 * log H * exp y) * (2 * √m * exp y) := by gcongr
    _ = _ := by ring

-- Series term indexed by the offset k from N.
def term (T : Target) (H N k : ℕ) : ℂ :=
  b T N (N+k) * (D H N k : ℂ)^3 * avg H (t N k * N)

lemma first_term (T : Target) (H N : ℕ) : term T H N 0 = b T N N := by
  have hj : (J H : ℂ) ≠ 0 := by exact_mod_cast (J_pos H).ne'
  simp [term, D, t, avg, cis, hj]

lemma sample (T : Target) (H : ℕ) (hN : 0 < N) (j : ℕ) :
    HasSum (fun k => b T N (N+k) * (D H N k : ℂ)^3 * cis (-y H j * (t N k * N)))
      (Q T N (far H N j) * Complex.exp (far H N j * log N)) := by
  have hz : 1/2 < (far H N j).re := by
    have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 1) (hn.trans (x_ge ..))
  have p := (hasSum_nat_add_iff' N).mpr (hasSum_Q T N hz)
  rw [Finset.sum_eq_zero, sub_zero] at p
  swap
  · intro m hm
    rw [b_vanish T (Finset.mem_range.mp hm), Complex.ofReal_zero, zero_mul]
  refine (p.mul_right (Complex.exp (far H N j * log N))).congr_fun ?_
  intro k
  rw [Nat.add_comm k N, D, cis, Complex.ofReal_exp, ← Complex.exp_nat_mul, mul_assoc,
    mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  have e : far H N j = x H N + (N * y H j : ℝ) * Complex.I := by
    rw [← im_far H N j]
    exact (Complex.re_add_im _).symm
  rw [e, t_eq hN]
  push_cast
  congr 2
  ring

lemma all_samples (T : Target) (H : ℕ) (hN : 0 < N) :
    HasSum (fun k => term T H N (k+1))
      ((∑ j ∈ Finset.range (J H), Q T N (far H N j) *
        Complex.exp (far H N j * log N)) / J H - b T N N) := by
  rw [hasSum_nat_add_iff 1, Finset.sum_range_one, first_term, sub_add_cancel]
  refine ((hasSum_sum (s := Finset.range (J H)) (fun j _ => sample T H hN j)).div_const
    (J H : ℂ)).congr_fun ?_
  intro k
  rw [term, avg, ← Finset.mul_sum, mul_div_assoc]

def weight (k : ℕ) : ℝ := (4 * 12^4) * (1 / (k:ℝ)^2)

lemma summable_weight : Summable (fun k => weight (k+1)) :=
  (summable_nat_add_iff 1).mpr
    ((summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _)

lemma weight_sum : (∑' k, weight (k+1)) ≤ 200000 := by
  have h := rpow_tsum (by norm_num : (-2:ℝ) < -1)
  simp only [rpow_neg (Nat.cast_nonneg ..), rpow_two] at h
  simp only [weight, one_div]
  rw [tsum_mul_left]
  linarith

lemma term_le (T : Target) {δ : ℝ} (hN : 0 < N) (hNH : N ≤ H^2) (hk : 0 < k)
    (hx : 12 ≤ x H N) (h : |b T N (N+k)| * D H N k ≤ δ) :
    ‖term T H N k‖ ≤ δ * weight k / N := by
  have hd := D_pos H N k
  have hδ : 0 ≤ δ := le_trans (by positivity) h
  rw [le_div_iff₀ (by positivity), term, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd]
  calc
    _ = |b T N (N+k)| * D H N k *
        (‖avg H (t N k * N)‖ * (D H N k * N)) * D H N k := by ring
    _ ≤ δ * (4 * (k:ℝ)^2) * (12^4 / (k:ℝ)^4) := by
        gcongr 2
        · exact ripple hN hk hNH
        · exact D_tail hN hk hx
    _ = _ := by rw [weight]; field_simp

end ExtractAux

public section
open ExtractAux

lemma far_im (H N : ℕ) {k : ℕ} (hk : k < J H) :
    |(far H N k).im| ≤ Real.pi * (far H N k).re := by
  rw [im_far, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), mul_comm]
  exact mul_le_mul (y_le hk) (x_ge H N) (Nat.cast_nonneg N) pi_pos.le

/-- Error charge (after multiplying by N/log p). -/
@[expose] def charge (T : Target) (H N : ℕ) :=
  27200000 * amp T * log H / √((far H N 0).re)

theorem extract (T : Target) {H N : ℕ} (s : Scale H N) (hx : 12 ≤ (far H N 0).re) :
    ‖(∑ k ∈ Finset.range (J H), Q T N (far H N k) *
      Complex.exp (far H N k * Real.log N)) / J H - b T N N‖ ≤
        charge T H N / 2 / N := by
  have hN : 0 < N := lt_of_lt_of_le (by decide) s.lo
  let δ := 68 * amp T * log H / √(x H N)
  have hδ : 0 ≤ δ := by
    have a := amp_pos T
    have b := log_natCast_nonneg H
    unfold δ
    positivity
  calc
    _ ≤ δ * (∑' k, weight (k+1)) / N :=
      (all_samples T H hN).norm_le_of_bounded
        ((summable_weight.hasSum.mul_left δ).div_const _)
        (fun k => term_le T hN s.hi k.succ_pos hx (small T s hx k.succ_pos))
    _ ≤ δ * 200000 / N := by gcongr; exact weight_sum
    _ = _ := by unfold δ x charge; ring

end
end BSDSpec.Recovery.Carleman

end OAI.NumberTheory.BirchSwinnertonDyer
