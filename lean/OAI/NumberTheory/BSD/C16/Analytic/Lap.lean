module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.BasicMoment

/-!
Laplace moments for a real variable on the half line, scaled so the
ramp maps to the pure exponential at its start. Uniqueness reduces to
the unit-interval moment problem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C16.Analytic

open RankCircuits.Zeta.Moments
open Real Set MeasureTheory

/-- Scaled Laplace transform at `s=n+1`: formally s² times the integral
of f(x) exp(-s x) dx. Substitute u = exp(-x). -/
def Lap (n : ℕ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Moment n (fun u => f (-log u)) (((n+2)/(n+1):ℝ)*a)

namespace Lap

variable {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}

private theorem moment (h : Lap n f a) :
    Moment n (fun u => f (-log u)) (((n+2)/(n+1):ℝ)*a) := h

theorem reval (h : Lap n f a) (e : a = b) : Lap n f b :=
  e ▸ h

theorem add (hf : Lap n f a) (hg : Lap n g b) :
    Lap n (fun x => f x + g x) (a+b) :=
  (hf.moment.add hg.moment).reval (by ring)

theorem sub (hf : Lap n f a) (hg : Lap n g b) :
    Lap n (fun x => f x - g x) (a-b) :=
  (hf.moment.sub hg.moment).reval (by ring)

theorem smul (hf : Lap n f a) (c : ℝ) :
    Lap n (fun x => c * f x) (c*a) :=
  (hf.moment.smul c).reval (by ring)

theorem div (hf : Lap n f a) (c : ℝ) :
    Lap n (fun x => f x / c) (a/c) :=
  (hf.moment.div c).reval (by ring)

theorem tsum {ι : Type*} [Countable ι] {F : ι → ℝ → ℝ} {v B : ι → ℝ}
    (h : ∀ i, Lap n (F i) (v i)) (hs : Summable B)
    (hb : ∀ i, ∀ u ∈ I, |u^n * F i (-log u)| ≤ B i) :
    Lap n (fun x => ∑' i, F i x) (∑' i, v i) := by
  unfold Lap
  rw [← tsum_mul_left]
  exact (Moment.tsum_both (fun i => (h i).moment) hs hb).1

theorem one (n : ℕ) : Lap n (fun _ => 1) (n+1) :=
  (unit n).reval (by cash)

theorem unique (h : ∀ n : ℕ, 2 ≤ n → ∃ v, Lap n f v ∧ Lap n g v) {x : ℝ}
    (hx : 0 ≤ x) : f x = g x := by
  have eq : (f (-log (exp (-x))) : ℂ) = g (-log (exp (-x))) := by
    apply moment_unique (f := fun u => ↑(f (-log u))) (g := fun u => ↑(g (-log u)))
    · intro n
      obtain ⟨v,hf,hg⟩ := h (2*n+2) (by omega)
      exact ⟨_,hf.moment.cast,hg.moment.cast⟩
    · exact ⟨exp_pos _, exp_le_one_iff.mpr (by cash)⟩
  simpa using eq

/-- Integration of a kernel starting at zero. -/
private theorem primitive (hf : Lap n f a) (hz : g 0 = 0)
    (hc : ContinuousOn (fun u : ℝ => u^n*g (-log u)) I)
    (hd : ∀ x, HasDerivAt g (f x) x) :
    Lap n g (a/(n+1)) := by
  let F := fun u : ℝ => u^(n+1)*g (-log u)
  have hcF : ContinuousOn F I := by
    simp only [F, pow_succ', mul_assoc]; exact continuousOn_id.mul hc
  have hdF : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt F
      (((n:ℝ)+1)*(u^n*g (-log u)) - u^n*f (-log u)) u := by
    intro u hu
    have : HasDerivAt (fun v => g (-log v)) (f (-log u)*(-u⁻¹)) u :=
      (hd _).comp u (hasDerivAt_log hu.1.ne').neg
    apply ((hasDerivAt_pow _ u).mul this).congr_deriv
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    cash [hu.1]
  have hi := (hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (n+1:ℝ)
  have hi' : IntervalIntegrable (fun u : ℝ => u^n * f (-log u)) volume 0 1 := hf.moment.int
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcF hdF (hi.sub hi')
  rw [intervalIntegral.integral_sub hi hi', intervalIntegral.integral_const_mul] at h
  simp [F, hz] at h
  refine ⟨hc,?_⟩
  have v := hf.moment.val
  simp only [RCLike.ofReal_real_eq_id, id_eq] at v ⊢
  cash

private theorem continuous_x {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun u : ℝ => u^n*(-log u)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [pow_succ, mul_neg, mul_assoc]
  exact ((continuous_id'.pow n).mul continuous_mul_log).neg

theorem linear (hn : 2 ≤ n) : Lap n (fun x => x) 1 :=
  (primitive (one n) rfl (continuous_x (by omega)).continuousOn hasDerivAt_id').reval (by cash)

theorem square (hn : 2 ≤ n) : Lap n (fun x => x^2/2) (1/(n+1)) := by
  apply primitive (linear hn)
  · norm_num
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hc := ((continuous_x (by omega : 1 ≤ n)).mul (continuous_x (le_refl 1))).div_const 2
    convert hc.continuousOn using 1
    ext u; rw [pow_succ, Pi.mul_apply]; ring
  · intro x; apply ((hasDerivAt_pow 2 x).div_const 2).congr_deriv
    norm_num

theorem ramp (hn : 2 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    Lap n (fun x => max (x-y) 0) (exp (-((n:ℝ)+1)*y)) := by
  let t := exp (-y)
  have ht : 0 < t := exp_pos _
  have ht' : t ≤ 1 := exp_le_one_iff.mpr (by cash)
  have hlog : log t = -y := log_exp _
  let F := fun u : ℝ => u^n * max (-log u-y) 0
  have hc : ContinuousOn F I := by
    apply ((((continuous_x (by omega : 1 ≤ n)).sub
      ((continuous_id'.pow n).mul (continuous_const (y := y)))).max
        (continuous_const (y := 0))).continuousOn).congr
    intro u hu
    exact show F u = max (u^n*(-log u)-u^n*y) 0 by
      simp [F, mul_max_of_nonneg _ _ (pow_nonneg hu.1 n), mul_sub]
  have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable F volume a b :=
    (hc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have tail : ∫ u in t..1, F u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) ?_]
    · simp
    rw [uIcc_of_le ht']
    intro u hu
    simp only [F, max_eq_right (by cash [log_le_log ht hu.1] : -log u-y ≤ 0), mul_zero]
  have body (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : F (t*u) = t^n * (u^n * -log u) := by
    rw [uIcc_of_le zero_le_one] at hu
    rcases hu with ⟨hu,hu'⟩
    rcases hu.eq_or_lt with h|h
    · subst u; simp [F, hy]
    unfold F
    rw [log_mul ht.ne' h.ne', hlog, max_eq_left (by cash [log_nonpos hu hu']), mul_pow]
    ring
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) F ht.ne'
  rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_congr body,
    intervalIntegral.integral_const_mul] at h
  refine ⟨hc, ?_⟩
  change _ * (∫ u in (0:ℝ)..1, F u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ _ le_rfl ht.le ht')
      (hi _ _ ht.le ht' le_rfl), tail, add_zero]
  rw [show -((n:ℝ)+1)*y = n*(-y) + -y by ring, exp_add, exp_nat_mul]
  have v := (linear hn).moment.val
  simp only [RCLike.ofReal_real_eq_id, id_eq] at v
  rw [eq_inv_mul_iff_mul_eq₀ ht.ne'] at h
  rw [← h]
  linear_combination exp (-y) ^ n * exp (-y) * v

theorem wave (hn : 2 ≤ n) (z : ℂ) (hz : z.re ≤ 1) :
    Lap n (fun x => (Complex.exp (z*x)).re)
      (((n:ℝ)+1)^2 * (1/((n:ℂ)+1-z)).re) := by
  let d := (n:ℂ) + -z
  have hd : 0 < d.re := by
    simp [d]; cash [show (2:ℝ) ≤ n by exact_mod_cast hn]
  let F := fun u : ℝ => (u:ℂ)^d
  have eq (u : ℝ) (hu : 0 ≤ u) :
      u^n * (Complex.exp (z * ((-log u:ℝ):ℂ))).re = Complex.reCLM (F u) := by
    rcases hu.eq_or_lt with e|hp
    · subst u
      simp only [zero_pow (by omega : n ≠ 0), zero_mul, F, Complex.ofReal_zero,
        Complex.zero_cpow (show d ≠ 0 by intro he; simp [he] at hd), map_zero]
    have h : (u:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [F, d, Complex.cpow_add _ _ h, Complex.cpow_natCast]
    rw [Complex.cpow_def_of_ne_zero h (-z), ← Complex.ofReal_log hp.le,
      show (↑(log u):ℂ) * -z = z * ((-log u:ℝ):ℂ) by push_cast; ring,
      ← Complex.ofReal_pow]
    rw [Complex.reCLM_apply, Complex.re_ofReal_mul]
  have hc : Continuous F := Complex.continuous_ofReal_cpow_const hd
  constructor
  · exact (Complex.reCLM.continuous.comp hc).continuousOn.congr (fun u hu => eq u hu.1)
  have hi : ∫ u in (0:ℝ)..1, F u = 1/((n:ℂ)+1-z) := by
    have hd' : d+1 ≠ 0 := by
      intro h; rw [eq_neg_of_add_eq_zero_left h, Complex.neg_re, Complex.one_re] at hd; cash
    rw [integral_cpow (.inl (by cash)), Complex.ofReal_zero, Complex.ofReal_one,
      Complex.one_cpow, Complex.zero_cpow hd', sub_zero,
      show d+1 = (n:ℂ)+1-z by dsimp [d]; ring]
  rw [intervalIntegral.integral_congr (g := fun u => Complex.reCLM (F u)) ?_,
    Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable ..), hi,
    Complex.reCLM_apply]
  · cash
  · rw [uIcc_of_le zero_le_one]; exact fun u hu => eq u hu.1

theorem expo (hn : 2 ≤ n) (r : ℝ) (hr : r ≤ 1) :
    Lap n (fun x => exp (r*x)) (((n:ℝ)+1)^2 / (n+1-r)) := by
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_natCast,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    ← Complex.ofReal_div, Complex.ofReal_re, mul_one_div] using wave hn r hr

theorem cosine (hn : 2 ≤ n) (t : ℝ) :
    Lap n (fun x => cos (t*x)) (((n:ℝ)+1)^2 * ((n+1)/((n+1)^2+t^2))) := by
  have h := wave hn (t * Complex.I) (by simp)
  simpa [Complex.exp_re, Complex.div_re, Complex.normSq_apply, sq] using h

end Lap

def zeroKernel (t x : ℝ) : ℝ := (1-cos (t*x))/t^2

theorem lap_zero {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    Lap n (zeroKernel t) (((n:ℝ)+1)/((n+1)^2+t^2)) :=
  (((Lap.one n).sub (Lap.cosine hn t)).div _).reval (by field_simp; ring)

theorem bound_zero (t x : ℝ) :
    |zeroKernel t x| ≤ 2/t^2 := by
  rw [zeroKernel, abs_div, abs_sq]
  gcongr; cash [abs_cos_le_one (t*x)]

def archKernel (d x : ℝ) : ℝ := (1-exp (-d*x))/d^2

theorem lap_arch {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    Lap n (archKernel d) (1/d - 1/((n:ℝ)+1+d)) :=
  (((Lap.one n).sub (Lap.expo hn _ (by cash))).div _).reval (by
    rw [sub_neg_eq_add]; field_simp; ring)

theorem bound_arch {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    |archKernel d x| ≤ 1/d^2 := by
  rw [archKernel, abs_div, abs_sq]
  gcongr
  cash [exp_le_one_iff.mpr (by cash : -d*x ≤ 0), exp_pos (-d*x)]

def poleKernel (x : ℝ) : ℝ := 4*(exp (x/2)+exp (-x/2)-2)

theorem lap_pole {n : ℕ} (hn : 2 ≤ n) :
    Lap n poleKernel (1/((n:ℝ)+1-1/2) + 1/(n+1+1/2)) := by
  rw [show poleKernel = (fun x => 4*(exp (1/2*x)+exp (-(1/2)*x)-2*1)) by
    ext; unfold poleKernel; ring_nf]
  apply ((((Lap.expo hn _ (by norm_num)).add (Lap.expo hn _ (by norm_num))).sub
    ((Lap.one n).smul 2)).smul 4).reval
  rw [sub_neg_eq_add]
  field_simp (disch := cash)
  ring

variable {ι : Type*} {F : ι → ℝ → ℝ} {B : ι → ℝ}

theorem bound_series (hs : Summable B) (hb : ∀ i x, 0 ≤ x → |F i x| ≤ B i)
    {x : ℝ} (hx : 0 ≤ x) :
    |∑' i, F i x| ≤ ∑' i, B i := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hs.hasSum (fun i => hb i _ hx)

theorem Lap.series [Countable ι] {n : ℕ} {v : ι → ℝ}
    (h : ∀ i, Lap n (F i) (v i)) (hs : Summable B) (hb : ∀ i x, 0 ≤ x → |F i x| ≤ B i) :
    Lap n (fun x => ∑' i, F i x) (∑' i, v i) := by
  apply Lap.tsum h hs
  intro i u hu
  rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1 n)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu.1 hu.2)).trans
    (hb i _ (neg_nonneg.mpr (log_nonpos hu.1 hu.2)))

end OAI.NumberTheory.BSD.C16.Analytic
