module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pulse.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Riemann
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Zeta.Zeta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Sparse


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
open Filter Real
open scoped ContDiff Topology

open P1 Common
private lemma vanishes (s : Riemann.zeros) : laplace (fun t => g t) s = 0 := by
  have hs := Riemann.real_part s
  have hp : 0 < s.val.re := by rw [hs]; norm_num
  have h0 : s.val ≠ 0 := fun h => by rw [h] at hp; simp at hp
  have hz := s.property.1
  rw [riemannZeta_def_of_ne_zero h0] at hz
  rw [transform h0 s.property.2.2, (div_eq_zero_iff.mp hz).resolve_right
    (Complex.Gammaℝ_ne_zero_of_re_pos hp)]
  ring

lemma count :
    Summable (fun s : Riemann.zeros => (Riemann.multiplicity s : ℝ) * (1 / (2 + ‖s.val‖)^4)) := by
  let r := (1 : Irr Gal(ℚ/ℚ))
  obtain ⟨_, _, h⟩ := maxMult_sparse ℚ
  refine ((Riemann.sum (fun z => 1 / (2 + ‖z‖)^4) _).mpr (Summable.hasSum ?_)).summable
  refine (h.summable_kernel 0).of_nonneg_of_le (by intro y; positivity) (fun y => ?_)
  rw [Interpolation.W, zero_sub, abs_neg, mul_one_div]
  apply div_le_div₀ (by positivity) (Nat.cast_le.mpr (mult_le_max r y)) (by positivity)
  have hn := Complex.abs_im_le_norm (center y)
  rw [center_im] at hn
  exact (pow_le_pow_left₀ (by positivity) (by gcongr : 2+|y| ≤ 2+‖center y‖) _).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg (center y)]) (by norm_num))

lemma heat (P : Pulse) :
    HasSum (fun s : Riemann.zeros =>
      Riemann.multiplicity s * ‖laplace (fun t => P.w t) s‖ ^ 2) (2 * P.heat) := by
  let p : P2.Zeta.Pulse := ⟨P.w, P.w.smooth, P.w.compact⟩
  have e : P4.Spoke.profile (fun _ => P.w) = (P2.Zeta.seam p).toProfile :=
    P2.Profile.ext fun z => (P4.Spoke.Valid.const _).apply z
  rw [Pulse.heat, e]
  exact P2.Zeta.zero_sum p

lemma heat_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Pulse) (E : ℝ),
      (∀ s : Riemann.zeros, (2+‖s.val‖)^2 * ‖laplace (fun t => P.w t) s‖ ≤ E) →
      P.heat ≤ C * E^2 := by
  refine ⟨1 + ∑' s : Riemann.zeros, (Riemann.multiplicity s : ℝ) * (1 / (2 + ‖s.val‖)^4),
    add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (by intro s; positivity)), fun P E h => ?_⟩
  have hp : 0 ≤ P.heat := P2.Profile.energy_nonneg _
  rw [add_mul]
  refine le_add_of_nonneg_of_le (by positivity)
    (le_trans (by linarith) (hasSum_le (fun s => ?_) (heat P) (count.hasSum.mul_right (E^2))))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity), show 4 = 2*2 by rfl,
    pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h s) _

variable {X : ℝ} {P : Pulse}

lemma tail_transform (s : Riemann.zeros) :
    laplace (fun t => trim X t) s = -laplace (fun t => remainder X t) s := by
  have e : (fun t => (trim X t : ℂ)) + (fun t => (remainder X t : ℂ)) =
      fun t => (g t : ℂ) := by funext; simp [remainder]
  have h : |s.val.re| < 2 := by rw [Riemann.real_part]; norm_num
  rw [eq_neg_iff_add_eq_zero, ← laplace_add
    ((compact (trim X)).ofReal.laplaceAt h ()).integrable
    ((tail_decay X).ofReal.laplaceAt h ()).integrable, e]
  exact vanishes s

lemma packet :
    ∀ᶠ X in atTop, ∀ P : Pulse,
      (∀ t, P.w t = (trim X).mass⁻¹ * trim X t) → ∀ s : Riemann.zeros,
      (2 + ‖s.val‖)^2 * ‖laplace (fun t => P.w t) s‖ ≤ exp (-π*X + 17*log X) := by
  filter_upwards [small_tail, large_core, eventually_gt_atTop 0,
    eventually_ge_atTop ((g 1)⁻¹ * 18)] with X hs hA hp hx P hP s
  have e : (fun t => (P.w t : ℂ)) = fun t => (((trim X).mass⁻¹:ℝ):ℂ) * trim X t := by
    funext t; rw [hP, Complex.ofReal_mul]
  have hm := mass_lower hp hA
  have hm' := (pos_g _).trans_le hm
  rw [e, laplace_const_mul, tail_transform, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ((tail_decay X).ofReal.laplace_rapid
    (by norm_num : (1:ℝ)<2) (by rw [Riemann.real_part]; norm_num) 2 ()) (by positivity)).trans ?_
  norm_num
  rw [show -(π*X) + 17*log X = log X + (-π*X + 16*log X) by ring, exp_add, exp_log hp,
    ← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (inv_anti₀ (pos_g _) hm)
    (by norm_num)).trans hx) (((tail_decay X).norm_ofReal 2).trans hs)
    (decayNorm_nonneg ..) hp.le

lemma square (hu : P.U = U X) :
    P.h^2 ≤ (P.L + 3 + exp 1)^2 * exp (log X) * (log X)^2 := by
  have ex : exp (log X) = exp P.U ^ 2 := by
    rw [sq, ← exp_add, hu, U, add_halves]
  rw [ex, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ P.h_pos.le ?_ _
  rw [show log X = 2*P.U by rw [hu, U]; ring, mul_comm _ (2*P.U)]
  have hp : 1 ≤ exp P.U := one_le_exp_iff.mpr P.radius.le
  rw [Pulse.h, Pulse.c, exp_add]
  have := P.radius
  gcongr
  nlinarith [P.slope]

lemma core : ∀ᶠ X : ℝ in atTop,
    ∃ P : Pulse, 2*P.U = log X ∧ P.error ≤ exp (-2*π*X + 38*log X) := by
  obtain ⟨L, hw⟩ := windows
  obtain ⟨C, hC, h⟩ := heat_le
  filter_upwards [hw, packet, eventually_ge_atTop 1,
    eventually_ge_atTop (3 * (L + 3 + exp 1)^2 * C)] with X hw hp hx hcost
  obtain ⟨P, hu, rfl, hP⟩ := hw
  refine ⟨P, by rw [hu, U]; ring, ?_⟩
  have hl := log_nonneg hx
  have hh := h P _ (hp P hP)
  calc
    P.error ≤ 3 * ((P.L+3+exp 1)^2 * exp (log X) * exp (log X)^2) *
        (C * exp (-π*X + 17*log X)^2) := by
      have ne : 0 ≤ P.heat := P2.Profile.energy_nonneg _
      rw [Pulse.error]
      gcongr
      exact (square hu).trans (by gcongr; linarith [add_one_le_exp (log X)])
    _ = (3 * (P.L+3+exp 1)^2*C) * (exp (log X) * exp (log X)^2 * exp (-π*X + 17*log X)^2) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (hcost.trans
        (exp_log (zero_lt_one.trans_le hx)).ge) (by positivity)).trans ?_
      simp only [sq, ← exp_add]
      ring_nf
      exact le_rfl

lemma tolerance :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ P : Pulse,
      2*P.U = log (C*(1+log (1/δ))) ∧ P.error ≤ δ := by
  have h : ∀ᶠ x in atTop, ∃ P : Pulse, 2*P.U = log x ∧ P.error ≤ exp (-x) := by
    filter_upwards [core, eventually_gt_atTop 0,
      isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/38)] with x hc hx hl
    obtain ⟨P, hp, he⟩ := hc
    rw [id_eq, Real.norm_of_nonneg hx.le, Real.norm_eq_abs] at hl
    refine ⟨P, hp, he.trans (exp_le_exp.mpr ?_)⟩
    nlinarith [pi_gt_three, le_abs_self (log x)]
  obtain ⟨y, hy⟩ := eventually_atTop.mp h
  refine ⟨max y 1, by positivity, fun δ hd hu => ?_⟩
  have hl := log_neg hd hu
  rw [one_div, log_inv]
  have h₁ : 1 ≤ max y 1 := le_max_right ..
  obtain ⟨P, hp, he⟩ := hy (max y 1 * (1 + -log δ))
    ((le_max_left ..).trans (le_mul_of_one_le_right (by positivity) (by linarith)))
  exact ⟨P, hp, he.trans ((exp_le_exp.mpr (by nlinarith)).trans (exp_log hd).le)⟩

lemma limit_bill (P : Pulse) (k : ℕ) (hk : 3 ≤ k) (T : ℝ) :
    Tendsto (P.bill k T) (𝓝[>] 0) (𝓝 (if k = 3 then P.error else 0)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  let v (x : ℝ) :=
    ((x^2 + T)*P.h*x + (3+n:ℕ)*P.heat) * P.h^2 * (P.h*x)^n / (P.width x)^(3+n)
  have h : ContinuousAt v 0 := by
    unfold v Pulse.width
    fun_prop (disch := simp)
  have e : v 0 = if 3+n = 3 then P.error else 0 := by
    cases n <;> simp [v, Pulse.width, Pulse.error]
    ring
  rw [← e]
  refine h.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Pulse.bill, show 3+n-1 = 2+n by omega, ← div_div]
  unfold v
  congr 1
  rw [eq_div_iff (by positivity)]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
