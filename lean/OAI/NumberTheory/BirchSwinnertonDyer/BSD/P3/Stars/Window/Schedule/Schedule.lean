module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Schedule

open Real Filter Topology
open scoped ContDiff

private def spike (z : ℂ) := Complex.exp (-z⁻¹)

section Disk
variable {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : dist z x ≤ x/2)

include hx hz

private lemma bounds : x/2 ≤ z.re ∧ ‖z‖ ≤ 2*x := by
  rw [dist_eq_norm] at hz
  constructor
  · have := Complex.re_le_norm ((x : ℂ) - z)
    rw [Complex.sub_re, Complex.ofReal_re,norm_sub_rev] at this
    linarith
  · have := norm_add_le (z-x) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hx.le] at this
    linarith

private lemma lower : x/2 ≤ ‖z‖ := (bounds hx hz).1.trans (Complex.re_le_norm _)

private lemma nz : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) (lower hx hz)

private lemma small (n : ℕ) : ‖spike z‖ ≤ n.factorial * (8*x)^n := by
  rw [spike, Complex.norm_exp, Complex.neg_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have : (8*x)⁻¹ ≤ z.re / ‖z‖^2 := calc
    _ = x/2 / (2*x)^2 := by field_simp; norm_num
    _ ≤ _ := by
      have := nz hx hz
      obtain ⟨lo,hi⟩ := bounds hx hz
      gcongr; linarith
  refine (exp_le_exp.mpr (neg_le_neg this)).trans ?_
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), mul_inv, mul_comm, ← div_eq_mul_inv,
    ← inv_pow]
  exact pow_div_factorial_le_exp _ (by positivity) _

private lemma d_spike : HasDerivAt spike (spike z / z^2) z := by
  have := (hasDerivAt_inv (norm_pos_iff.mp (nz hx hz))).neg.cexp
  simpa [div_eq_mul_inv,spike] using! this

private lemma small_deriv : ‖deriv spike z‖ ≤ 512 := by
  have := nz hx hz
  rw [(d_spike hx hz).deriv, norm_div, norm_pow, div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := small hx hz 2
    _ = 512 * (x/2)^2 := by norm_num [Nat.factorial]; ring
    _ ≤ _ := by have := lower hx hz; gcongr

private lemma lip : ‖spike z - spike x‖ ≤ 512 * dist z x := by
  rw [dist_eq_norm]
  exact (convex_closedBall (x : ℂ) (x/2)).norm_image_sub_le_of_norm_deriv_le
    (fun _ h => (d_spike hx h).differentiableAt) (fun _ => small_deriv hx)
    (Metric.mem_closedBall_self (by positivity)) hz

end Disk

private lemma real_deriv {f : ℂ → ℂ} {x : ℝ} (hf : AnalyticAt ℂ f x) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (f t).re) x = (iteratedDeriv n f x).re := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',← ih hf.deriv]
    refine EventuallyEq.iteratedDeriv_eq n ?_
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hf.eventually_analyticAt]
      with t ht
    exact ht.differentiableAt.hasDerivAt.real_of_complex.deriv

private def soft (z : ℂ) := spike z / (spike z + spike (1-z))

private lemma spike_ofReal {x : ℝ} (hx : 0 < x) : spike x = expNegInvGlue x := by
  simp [spike,expNegInvGlue,hx.not_ge]

private lemma big {x : ℝ} (hx : 1/2 ≤ x) : 1/16 ≤ expNegInvGlue x := by
  refine le_trans ?_ (expNegInvGlue.monotone hx)
  rw [expNegInvGlue, _root_.ite_eq_right (by norm_num)]
  calc
    _ = (-1/2 + 1 : ℝ)^4 := by norm_num
    _ ≤ exp (-1/2) ^ 4 := by gcongr; exact add_one_le_exp _
    _ = _ := by rw [← exp_nat_mul]; norm_num

private lemma soft_disk {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2)
    {z : ℂ} (hz : dist z x ≤ x/32768) (n : ℕ) :
    DifferentiableAt ℂ soft z ∧ ‖soft z‖ ≤ 32 * (n.factorial * (8*x)^n) := by
  have hy : 0 < 1-x := by linarith
  have h₁ : dist z x ≤ x/2 := by linarith
  have E : dist (1-z) ((1-x : ℝ) : ℂ) = dist z x := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, dist_sub_left]
  have h₂ : dist (1-z) ((1-x : ℝ) : ℂ) ≤ (1-x)/2 := by linarith
  have a := Complex.re_le_norm (spike x - spike z)
  rw [Complex.sub_re,norm_sub_rev] at a
  have a' := a.trans (lip hx h₁)
  have b := Complex.re_le_norm (spike (1-x : ℝ) - spike (1-z))
  rw [Complex.sub_re,norm_sub_rev] at b
  have b' := b.trans (lip hy h₂)
  rw [spike_ofReal hx, Complex.ofReal_re] at a'
  rw [spike_ofReal hy, Complex.ofReal_re,E] at b'
  have lo : 1/32 ≤ ‖spike z + spike (1-z)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re]
    linarith [big (x := 1-x) (by linarith), expNegInvGlue.nonneg x]
  constructor
  · have f := (d_spike hx h₁).differentiableAt
    have g := (d_spike hy h₂).differentiableAt
    exact f.div (f.add (g.comp z (differentiableAt_const _ |>.sub differentiableAt_id)))
      (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/32).trans_le lo))
  · rw [soft,norm_div]
    calc
      _ ≤ n.factorial * (8*x)^n / (1/32) := by gcongr; exact small hx h₁ _
      _ = _ := by ring

private lemma soft_bound {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) {n : ℕ} (hn : 1 ≤ n) :
    |iteratedDeriv n smoothTransition x| ≤ (n.factorial : ℝ)^2 * 8388608^n := by
  have hr : 0 < x/32768 := by positivity
  have hf : DifferentiableOn ℂ soft (Metric.closedBall x (x/32768)) :=
    fun _ hz => (soft_disk hx hx' hz n).1.differentiableWithinAt
  have an := hf.analyticAt (Metric.closedBall_mem_nhds _ hr)
  have bd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.diffContOnCl_ball (by exact subset_rfl))
    (fun z hz => (soft_disk hx hx' (Metric.mem_sphere.mp hz).le n).2)
  have e : smoothTransition =ᶠ[𝓝 x] fun t => (soft t).re := by
    filter_upwards [Ioo_mem_nhds hx (show x < 1 by linarith)] with t ht
    have : soft t = smoothTransition t := by
      rw [soft, spike_ofReal ht.1, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        spike_ofReal (sub_pos.mpr ht.2), smoothTransition]
      push_cast
      rfl
    rw [this,Complex.ofReal_re]
  rw [e.iteratedDeriv_eq, real_deriv an]
  refine ((Complex.abs_re_le_norm _).trans bd).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ n.factorial * (32^n * (n.factorial * (8*x)^n)) := by
      gcongr
      exact le_self_pow₀ (by norm_num) (by omega)
    _ = _ := by
      rw [mul_left_comm (32^n), ← mul_pow, mul_assoc ((n.factorial : ℝ)^2), ← mul_pow]
      ring_nf

lemma ninfty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top

lemma smooth (n : ℕ) : ContDiff ℝ n smoothTransition :=
  (smoothTransition.contDiff (n := ⊤)).of_le (ninfty _)

private lemma nonpos {x : ℝ} (hx : x ≤ 0) (n : ℕ) :
    iteratedDeriv n smoothTransition x = 0 := by
  have : x ∈ closure (Set.Iio 0) := by rwa [closure_Iio]
  refine (isClosed_eq ((smooth n).continuous_iteratedDeriv' _) continuous_const).closure_subset
    (closure_mono ?_ this)
  intro y hy
  have e : smoothTransition =ᶠ[𝓝 y] fun _ => 0 :=
    (ge_mem_nhds (Set.mem_Iio.mp hy)).mono fun _ => smoothTransition.zero_of_nonpos
  change iteratedDeriv n smoothTransition y = 0
  simp [e.iteratedDeriv_eq]

lemma transition (n : ℕ) (x : ℝ) :
    |iteratedDeriv n smoothTransition x| ≤ (n.factorial : ℝ)^2 * 8388608^n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa [abs_of_nonneg (smoothTransition.nonneg _)] using smoothTransition.le_one x
  have half {y : ℝ} (hy : y ≤ 1/2) :
      |iteratedDeriv n smoothTransition y| ≤ (n.factorial : ℝ)^2 * 8388608^n := by
    rcases le_or_gt y 0 with h|h
    · rw [nonpos h, abs_zero]; positivity
    exact soft_bound h hy hn
  rcases le_total x (1/2) with h|h
  · exact half h
  have e : smoothTransition = fun y => 1 - smoothTransition (1-y) := by
    funext y
    unfold smoothTransition
    rw [sub_sub_cancel, add_comm (expNegInvGlue (1-y))]
    field_simp [(smoothTransition.pos_denom y).ne']
    ring
  rw [e, iteratedDeriv_const_sub hn, iteratedDeriv_neg, abs_neg, iteratedDeriv_comp_const_sub]
  simpa [abs_mul] using half (y := 1-x) (by linarith)

theorem base_exists (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |iteratedDeriv n smoothTransition x| ≤ c :=
  ⟨_, by positivity, transition n⟩

/-- Order-two Gevrey estimates, with prefactor `h` and rate constant `r`. -/
structure Gev (h r : ℝ) (f : ℝ → ℝ) : Prop where
  factor : 0 ≤ h
  rate : 0 ≤ r
  smooth : ContDiff ℝ ∞ f
  bound : ∀ n x, |iteratedDeriv n f x| ≤ h * ((n.factorial : ℝ)^2 * r^n)

variable {h r h' r' : ℝ} {f g : ℝ → ℝ}

lemma Gev.mono (p : Gev h r f) (a : h ≤ h') (b : r ≤ r') : Gev h' r' f :=
  ⟨p.factor.trans a, p.rate.trans b, p.smooth, fun n x =>
    (p.bound n x).trans (by have := p.rate; have := p.factor.trans a; gcongr)⟩

lemma Gev.mul (p : Gev h r f) (q : Gev h' r' g) :
    Gev (h*h') (r+r') (fun x => f x * g x) := by
  have := p.factor
  have := p.rate
  have := q.factor
  have := q.rate
  refine ⟨by positivity, by positivity, p.smooth.mul q.smooth, fun n x => ?_⟩
  change |iteratedDeriv n (f * g) x| ≤ _
  rw [iteratedDeriv_mul (p.smooth.of_le (ninfty _)).contDiffAt
    (q.smooth.of_le (ninfty _)).contDiffAt, add_pow, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_mul, Nat.abs_cast]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (p.bound i x) (by positivity))
    (q.bound (n-i) x) (by positivity) (by positivity)).trans ?_
  have : (i.factorial : ℝ) * (n-i).factorial ≤ n.factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) (Nat.factorial_mul_factorial_dvd_factorial
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  calc
    _ = h * h' * (((i.factorial : ℝ) * (n-i).factorial)^2 *
        (r^i * r'^(n-i) * (n.choose i : ℝ))) := by ring
    _ ≤ _ := by gcongr

lemma Gev.smul (p : Gev h r f) {s : ℝ} (hs : 0 ≤ s) :
    Gev (s*h) r (fun x => s * f x) := by
  refine ⟨mul_nonneg hs p.factor,p.rate,contDiff_const.mul p.smooth, fun n x => ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (p.bound n x) hs

lemma step {s r : ℝ} (hs : |s| ≤ r) (a : ℝ) :
    Gev 1 (8388608 * r) (fun x => smoothTransition (s * (x+a))) := by
  refine ⟨zero_le_one, by have := (abs_nonneg _).trans hs; positivity,
    smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const)),
    fun n x => ?_⟩
  rw [iteratedDeriv_comp_add_const n (fun y => smoothTransition (s * y)),
    iteratedDeriv_comp_const_mul (smooth n), abs_mul, abs_pow, mul_comm (|s| ^ n),
    one_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul (transition _ _) (pow_le_pow_left₀ (by positivity) hs n) (by positivity)
    (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Schedule
