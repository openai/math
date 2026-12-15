module

public import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
import OAI.NumberTheory.Beal.PrimeEstimate.Contour

/-! # Desmoothing and removing prime powers -/

open Real Filter Chebyshev MeasureTheory

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {L x : ℝ}

lemma error_change {s t : ℝ} (h : s ≤ t) :
    error s ≤ error t + (t-s)*exp t := by
  unfold error
  have he : (s-t+1)*exp t ≤ exp s := by
    apply (mul_le_mul_of_nonneg_right (add_one_le_exp (s-t)) (exp_pos _).le).trans
    rw [← exp_add,sub_add_cancel]
  linarith [psi_mono (exp_le_exp.mpr h)]

lemma desmooth {d B : ℝ} (hd : 0 < d)
    (hb : ∀ t ∈ Set.Icc (x-d) (x+d), |smooth t| ≤ d*B) :
    |error x| ≤ 2*B + d*exp (x+d) := by
  let D := d*exp (x+d)
  have e (a b : ℝ) : ∫ t in a..b, error t = smooth b - smooth a :=
    (eq_sub_iff_add_eq'.mpr
      (intervalIntegral.integral_add_adjacent_intervals (error_ii _ _) (error_ii _ _)))
  have hl : x-d ≤ x := by linarith
  have hr : x ≤ x+d := by linarith
  have hx := abs_le.mp (hb x ⟨hl,hr⟩)
  apply abs_le.mpr
  constructor
  · have h : (∫ t in x-d..x, error t) ≤ ∫ _t : ℝ in x-d..x, error x + D :=
      intervalIntegral.integral_mono_on hl (error_ii _ _) intervalIntegrable_const
        (fun t ht => (error_change ht.2).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.1]) (exp_le_exp.mpr hr) (exp_pos _).le hd.le)))
    rw [e, intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at h
    change -(2*B+D) ≤ _
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨le_rfl,hl.trans hr⟩)).2]
  · have h : (∫ _t : ℝ in x..x+d, error x - D) ≤ ∫ t in x..x+d, error t :=
      intervalIntegral.integral_mono_on hr intervalIntegrable_const (error_ii _ _)
        (fun t ht => sub_le_iff_le_add.mpr ((error_change ht.1).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.2]) (exp_le_exp.mpr ht.2) (exp_pos _).le hd.le))))
    rw [e, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
    change _ ≤ 2*B+D
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨hl.trans hr,le_rfl⟩)).2]

lemma psi_estimate (h : Large L) (hx : x = 10^12 * L^2) :
    |error x| ≤ 3 * exp (x - 2*L) := by
  have hL := h.one
  have hd : exp (-3*L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  apply (desmooth (exp_pos (-3*L)) (B := exp (x-2*L)) ?_).trans
  · rw [← exp_add]
    linarith [exp_le_exp.mpr (show -3*L + (x + exp (-3*L)) ≤ x - 2*L by linarith)]
  rintro t ⟨hl,hr⟩
  apply (smooth_bound h (by nlinarith) (by nlinarith)).trans
  rw [← exp_add,exp_le_exp]
  linarith

lemma theta_estimate (h : Large L) (hx : x = 10^12 * L^2) :
    |θ (exp x) - exp x| ≤ exp (x-L) := by
  have hL := h.one
  have he : √(exp x) = exp (x/2) := by
    rw [sqrt_eq_rpow,rpow_def_of_pos (exp_pos x),log_exp]
    ring_nf
  have hz := abs_psi_sub_theta_le_sqrt_mul_log
    (one_le_exp (show 0 ≤ x by rw [hx]; positivity))
  rw [he,log_exp,mul_right_comm] at hz
  have hz' : |ψ (exp x) - θ (exp x)| ≤ exp (x-2*L) := by
    apply (hz.trans (mul_le_mul_of_nonneg_right
      (show 2*x ≤ exp L by nlinarith [h.big]) (exp_pos _).le)).trans
    rw [← exp_add, exp_le_exp]
    nlinarith
  calc
    _ ≤ |θ (exp x) - ψ (exp x)| + |error x| := abs_sub_le _ _ _
    _ ≤ exp (x-2*L) + 3 * exp (x-2*L) :=
      add_le_add (by rwa [abs_sub_comm]) (psi_estimate h hx)
    _ = 4 * exp (x-2*L) := by ring
    _ ≤ exp L * exp (x-2*L) := mul_le_mul_of_nonneg_right (by linarith [h.exp]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

@[expose] public noncomputable def th (x : ℝ) := ∑ p ∈ primes x, log p.val

lemma th_eq (x : ℝ) : th x = θ (exp x) := by
  rw [th, theta]
  refine Finset.sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    (fun _ _ => rfl)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨p.property.pos,
      Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp
        (mem_primes.mp hp))⟩, p.property⟩
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨h,hp⟩
    exact ⟨⟨p,hp⟩, mem_primes.mpr ((log_le_iff_le_exp
      (show (0:ℝ) < p by exact_mod_cast hp.pos)).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp (Finset.mem_Ioc.mp h).2)), rfl⟩

public lemma th_mono : Monotone th :=
  fun _ _ h => by rw [th_eq, th_eq]; exact theta_mono (exp_le_exp.mpr h)

public theorem pnt :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, |th x - exp x| ≤ exp (x - c * √x) := by
  have hc : (0:ℝ) < 1/10^6 := by norm_num
  refine ⟨_, hc, ?_⟩
  filter_upwards [(tendsto_sqrt_atTop.const_mul_atTop hc).eventually eventually_large,
    eventually_ge_atTop 0] with x h hx
  rw [th_eq]
  exact theta_estimate h (by rw [mul_pow, sq_sqrt hx]; ring)

end OAI.NumberTheory.Beal.PrimeEstimate
