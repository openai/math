module

public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Taylor truncations and tails of holomorphic functions

Taylor truncations at zero are polynomials in the argument. The Taylor
tail is the analytic extension across zero of the remainder divided by the
corresponding power of the argument. Cauchy's estimates bound the
coefficients and the error on smaller disks.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis

open Filter Finset Metric Topology PowerSeries OAI.NumberTheory.Transcendence

/-- Taylor coefficient of degree `j` at `z`. -/
def taylorCoefficient (z : ℂ) (j : ℕ) (f : ℂ → ℂ) : ℂ :=
  coeff j (taylorSeries z f)

/-- Taylor polynomial at zero using the first `n` coefficients. -/
def taylorTruncation (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ range n, taylorCoefficient 0 i f * z^i

variable {f g : ℂ → ℂ} {z : ℂ}

lemma taylorCoefficient_congr (h : f =ᶠ[𝓝 z] g) (j : ℕ) :
    taylorCoefficient z j f = taylorCoefficient z j g := congrArg (coeff j) (taylorSeries_congr h)

lemma taylorCoefficient_analytic (hf : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (fun w => taylorCoefficient w j f) z := by
  simp only [taylorCoefficient, coeff_taylorSeries, iteratedDeriv_eq_iterate]
  exact (hf.iterated_deriv j).div_const

lemma taylorCoefficient_sub (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (j : ℕ) :
    taylorCoefficient z j (fun w => f w - g w) = taylorCoefficient z j f - taylorCoefficient z j g := by
  unfold taylorCoefficient
  rw [taylorSeries_fun_sub hf hg, map_sub]

lemma taylorCoefficient_sum {ι : Type} {f : ι → ℂ → ℂ} {s : Finset ι}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) (j : ℕ) :
    taylorCoefficient z j (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, taylorCoefficient z j (f i) := by
  unfold taylorCoefficient
  rw [taylorSeries_fun_sum hf, map_sum]

lemma taylorCoefficient_const_mul (z : ℂ) (j : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    taylorCoefficient z j (fun w => c * f w) = c * taylorCoefficient z j f := by
  unfold taylorCoefficient
  rw [taylorSeries_const_mul, coeff_C_mul]

lemma taylorCoefficient_pow (j n : ℕ) :
    taylorCoefficient 0 j (fun w => w^n) = if j = n then 1 else 0 := by
  rw [taylorCoefficient, taylorSeries_fun_pow (f := fun w => w) analyticAt_id]
  simp [coeff_X_pow]

lemma taylorCoefficient_zero (z : ℂ) (f : ℂ → ℂ) : taylorCoefficient z 0 f = f z := by simp [taylorCoefficient]

lemma taylorCoefficient_const (z : ℂ) (j : ℕ) (c : ℂ) :
    taylorCoefficient z j (fun _ => c) = if j = 0 then c else 0 := by
  rw [taylorCoefficient, taylorSeries_const, coeff_C]

lemma taylorCoefficient_mul (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (j : ℕ) :
    taylorCoefficient z j (fun w => f w * g w) =
      ∑ a ∈ antidiagonal j, taylorCoefficient z a.1 f * taylorCoefficient z a.2 g := by
  unfold taylorCoefficient
  rw [taylorSeries_fun_mul hf hg, coeff_mul]

lemma taylorCoefficient_shift (hf : AnalyticAt ℂ f 0) (n j : ℕ) :
    taylorCoefficient 0 j (fun w => w^n * f w) =
      if n ≤ j then taylorCoefficient 0 (j-n) f else 0 := by
  have h : AnalyticAt ℂ (fun w : ℂ => w) 0 := analyticAt_id
  rw [taylorCoefficient, taylorSeries_fun_mul (h.fun_pow n) hf, taylorSeries_fun_pow h, taylorSeries_fun_id,
    map_zero, add_zero, coeff_X_pow_mul']
  rfl

lemma analyticAt_taylorTruncation (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (taylorTruncation f n) z :=
  Finset.analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))

lemma taylorCoefficient_truncation (f : ℂ → ℂ) (n j : ℕ) :
    taylorCoefficient 0 j (taylorTruncation f n) = if j < n then taylorCoefficient 0 j f else 0 := by
  unfold taylorTruncation
  rw [taylorCoefficient_sum (by intros; fun_prop)]
  simp [taylorCoefficient_const_mul, taylorCoefficient_pow]

lemma taylorCoefficient_mul_truncation_of_lt (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {n k : ℕ} (h : k < n) :
    taylorCoefficient 0 k (fun z => f z * taylorTruncation g n z) =
      taylorCoefficient 0 k (fun z => f z * g z) := by
  rw [taylorCoefficient_mul hf (analyticAt_taylorTruncation ..), taylorCoefficient_mul hf hg]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_antidiagonal] at ha
  rw [taylorCoefficient_truncation, ite_eq_left (by omega)]

lemma taylorCoefficient_mul_truncation_split (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {j n k : ℕ} (e : k = j + n + 1) :
    taylorCoefficient 0 k (fun z => f z * taylorTruncation g (n+1) z) +
      taylorCoefficient 0 k (fun z => g z * taylorTruncation f (j+1) z) =
      taylorCoefficient 0 k (fun z => f z * g z) := by
  simp_rw [mul_comm (g _) (taylorTruncation ..)]
  rw [taylorCoefficient_mul hf (analyticAt_taylorTruncation ..), taylorCoefficient_mul (analyticAt_taylorTruncation ..) hg, taylorCoefficient_mul hf hg,
    ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_antidiagonal] at ha
  rw [taylorCoefficient_truncation, taylorCoefficient_truncation]
  split_ifs <;> first | omega | simp

/-- The Taylor remainder after division by the corresponding monomial,
extended analytically across zero when `f` is analytic there. -/
def taylorTail (f : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  Classical.epsilon fun F => AnalyticAt ℂ F 0 ∧
    (fun z => z^n * F z) = fun z => f z - taylorTruncation f n z

private lemma taylorTail_spec (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    AnalyticAt ℂ (taylorTail f n) 0 ∧
    (fun z => z^n * taylorTail f n z) = fun z => f z - taylorTruncation f n z := by
  apply Classical.epsilon_spec (p := fun F => AnalyticAt ℂ F 0 ∧
      (fun z => z^n * F z) = fun z => f z - taylorTruncation f n z)
  obtain ⟨F,ha,e⟩ := hf.exists_eq_sum_add_pow_mul n
  refine ⟨F,ha,funext fun z => ?_⟩
  rw [eq_sub_iff_add_eq, add_comm, taylorTruncation, e z, smul_eq_mul (z^n)]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [taylorCoefficient, coeff_taylorSeries, smul_eq_mul]
  ring

lemma taylorCoefficient_tail (hf : AnalyticAt ℂ f 0) (n j : ℕ) :
    taylorCoefficient 0 j (taylorTail f n) = taylorCoefficient 0 (n+j) f := by
  obtain ⟨ha,e⟩ := taylorTail_spec hf n
  have h := congrArg (taylorCoefficient 0 (n+j)) e
  rwa [taylorCoefficient_shift ha, ite_eq_left (by omega), Nat.add_sub_cancel_left,
    taylorCoefficient_sub hf (analyticAt_taylorTruncation ..), taylorCoefficient_truncation, ite_eq_right (by omega), sub_zero] at h

lemma taylorTail_eventuallyEq_div (hf : AnalyticAt ℂ f 0) (hz : z ≠ 0) (n : ℕ) :
    taylorTail f n =ᶠ[𝓝 z] fun w => (w^n)⁻¹ * (f w - taylorTruncation f n w) := by
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero n hw)).mpr
    (congrFun (taylorTail_spec hf n).2 w)

lemma analyticAt_taylorTail (hf : AnalyticAt ℂ f 0) (hz : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (taylorTail f n) z := by
  by_cases h : z = 0
  · subst z; exact (taylorTail_spec hf n).1
  exact (((analyticAt_id.pow n).inv (pow_ne_zero n h)).mul
    (hz.sub (analyticAt_taylorTruncation ..))).congr (taylorTail_eventuallyEq_div hf h n).symm

variable {r C : ℝ}

private lemma diffContOnCl_ball_of_analyticOnNhd (hf : AnalyticOnNhd ℂ f (closedBall z r)) :
    DiffContOnCl ℂ f (ball z r) :=
  hf.differentiableOn.diffContOnCl_ball .rfl

lemma norm_taylorCoefficient_le (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hC : ∀ w ∈ sphere z r, ‖f w‖ ≤ C) (j : ℕ) :
    ‖taylorCoefficient z j f‖ ≤ C / r^j :=
  norm_coeff_taylorSeries_le hr (diffContOnCl_ball_of_analyticOnNhd hf) hC j

lemma norm_sub_taylorTruncation_le {s : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hC : ∀ w ∈ sphere 0 r, ‖f w‖ ≤ C) (hz : ‖z‖ ≤ s) (hs : s < r) (n : ℕ) :
    ‖f z - taylorTruncation f n z‖ ≤ C * (s/r)^n / (1 - s/r) := by
  have sn := (norm_nonneg _).trans hz
  have hr := sn.trans_lt hs
  have sum : HasSum (fun i => taylorCoefficient 0 i f * z^i) (f z) := by
    simpa only [sub_zero, taylorCoefficient] using hasSum_taylorSeries
      (diffContOnCl_ball_of_analyticOnNhd hf).differentiableOn (mem_ball_zero_iff.mpr (hz.trans_lt hs))
  rw [norm_sub_rev]
  refine norm_sub_le_of_geometric_bound_of_hasSum ((div_lt_one hr).mpr hs)
    (fun i => ?_) sum n
  rw [norm_mul, norm_pow, div_pow, mul_div_left_comm, mul_comm (s ^ i)]
  exact mul_le_mul (norm_taylorCoefficient_le hr hf hC i) (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (by positivity) ((norm_nonneg _).trans (norm_taylorCoefficient_le hr hf hC i))

/-- A bound on the Taylor polynomial valid at every evaluation point. -/
lemma norm_taylorTruncation_le (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 (2*r)))
    (hC : ∀ w ∈ sphere 0 (2*r), ‖f w‖ ≤ C) (z : ℂ) (n : ℕ) :
    ‖taylorTruncation f (n+1) z‖ ≤ (2*C) * (max 1 (‖z‖/r))^n := by
  let a := max 1 (‖z‖/r)
  have h i := norm_taylorCoefficient_le (by positivity) hf hC i
  have cp : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  have a1 : 1 ≤ a := le_max_left ..
  calc
    _ ≤ ∑ i ∈ range (n+1), C * a^n * (1/2:ℝ)^i := by
      apply norm_sum_le_of_le
      intro i hi
      have hp : (‖z‖/r)^i ≤ a^n :=
        (pow_le_pow_left₀ (by positivity) (le_max_right 1 (‖z‖/r)) _).trans
          (pow_le_pow_right₀ a1 (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      rw [norm_mul, norm_pow]
      calc
        _ ≤ C / (2*r)^i * ‖z‖^i := by gcongr; exact h i
        _ = C * (‖z‖/r)^i * (1/2)^i := by rw [mul_pow, div_pow, div_pow, one_pow]; ring
        _ ≤ _ := by gcongr
    _ ≤ C * a^n * 2 := by
      rw [← mul_sum]
      gcongr
      rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
      linarith only [show (0:ℝ) ≤ (1/2)^(n+1) by positivity]
    _ = _ := by unfold a; ring

/-- The Taylor coefficients of the tail at a nonzero point in terms of
the coefficients of the function there and the discarded coefficients at zero. -/
lemma taylorCoefficient_tail_at_ne_zero (hf : AnalyticAt ℂ f 0) (nz : z ≠ 0)
    (hz : AnalyticAt ℂ f z) (n j : ℕ) :
    taylorCoefficient z j (taylorTail f n) =
      (∑ i ∈ range (j+1), taylorCoefficient z i f * taylorCoefficient z (j-i) (fun w => (w^n)⁻¹)) -
        ∑ k ∈ range n, taylorCoefficient 0 k f * taylorCoefficient z j (fun w => w^k * (w^n)⁻¹) := by
  have inv : AnalyticAt ℂ (fun w => (w^n)⁻¹) z :=
    (analyticAt_id.fun_pow n).fun_inv (pow_ne_zero n nz)
  have expn : taylorTail f n =ᶠ[𝓝 z] fun w =>
      f w * (w^n)⁻¹ - ∑ k ∈ range n, taylorCoefficient 0 k f * (w^k * (w^n)⁻¹) := by
    filter_upwards [taylorTail_eventuallyEq_div hf nz n] with w hw
    rw [hw, taylorTruncation, mul_comm _ (_ - _), sub_mul, sum_mul]
    simp only [mul_assoc]
  have terms (k) (_ : k ∈ range n) :
      AnalyticAt ℂ (fun w => taylorCoefficient 0 k f * (w^k * (w^n)⁻¹)) z :=
    analyticAt_const.mul ((analyticAt_id.pow k).mul inv)
  rw [taylorCoefficient_congr expn, taylorCoefficient_sub (hz.fun_mul inv) (Finset.analyticAt_fun_sum _ terms),
    taylorCoefficient_mul hz inv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, taylorCoefficient_sum terms]
  simp only [taylorCoefficient_const_mul]

end OAI.Analysis
