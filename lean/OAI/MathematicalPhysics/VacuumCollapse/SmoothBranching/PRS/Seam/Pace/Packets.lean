module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace.Currency
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sliding packets

To pay a single channel we decompose the desired scalar signal by
a sliding Fejér window of large size L (standard finite). We prove:

* reconstruction to arbitrary uniform error for uniformly continuous
  bounded input, using a fixed bounded frequency band;
* an approximate carrier law on shifting the window, with errors
  summing in absolute value like `shift * sqrt(N) / L` where
  `N / L` is fixed. The gain comes from a Bessel estimate.

We pay using bounded lifts of pure carriers through the symbol;
then finish the proof of `Pace.Solver` (cf. PRS I.D.6–7).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped RealArith

open Filter Set Topology Ultra
open scoped FastInstances FastInstances.Normed Fast

open scoped Real ComplexConjugate

structure Band where
  n : ℕ
  hn : 0 < n
  L : ℝ
  hl : 0 < L

namespace Band

variable (b : Band)

/-! ## Fejér mass and bounds -/

abbrev J := Fin b.n × Fin b.n
def index (i : b.J) : ℝ := (i.1.val:ℝ) - i.2.val
def freq (i : b.J) := b.index i * (π / b.L)

def lamp (i : b.J) (x : ℝ) := phase (b.freq i * x)

def line (x : ℝ) := ∑ i : Fin b.n, phase (π / b.L * x) ^ i.val
def kernel (x : ℝ) := ‖b.line x‖^2

def mass := 2*b.L*b.n

lemma np : 0 < (b.n:ℝ) := Nat.cast_pos.mpr b.hn
lemma mp : 0 < b.mass := mul_pos (by have := b.hl; positivity) b.np

lemma order : -b.L ≤ b.L := by rarith [b.hl]
lemma freq_bound (i : b.J) : |b.freq i| ≤ π * (b.n / b.L) := by
  have h : |b.index i| ≤ b.n := by
    have h₁ := (Nat.cast_lt (α := ℝ)).mpr i.1.isLt
    have h₂ := (Nat.cast_lt (α := ℝ)).mpr i.2.isLt
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (by positivity)).trans h₁.le, (sub_le_self _ (by positivity)).trans h₂.le⟩
  have hπ := div_pos Real.pi_pos b.hl
  rw [freq, abs_mul, abs_of_pos hπ]
  exact (mul_le_mul_of_nonneg_right h hπ.le).trans (by rw [mul_div_assoc', mul_div_assoc', mul_comm _ π])

lemma lamp_cont (i : b.J) : Continuous (b.lamp i) := phase_cont.comp (by fun_prop)

lemma lamp_add (i : b.J) (x y : ℝ) : b.lamp i (x+y) = b.lamp i x * b.lamp i y := by
  rw [lamp, mul_add, phase_add]; rfl
lemma lamp_norm (i : b.J) (x : ℝ) : ‖b.lamp i x‖ = 1 := phase_norm _
lemma lamp_zero (i : b.J) : b.lamp i 0 = 1 := by simp [lamp, phase_zero]
lemma lamp_conj (i : b.J) (x : ℝ) : conj (b.lamp i x) = b.lamp i (-x) := by
  simp [lamp, phase, ← Complex.exp_conj]

lemma kn (x : ℝ) : 0 ≤ b.kernel x := sq_nonneg _
lemma kernel_cont : Continuous b.kernel := by
  have hp := phase_cont
  unfold kernel line; fun_prop

lemma kernel_sum (x : ℝ) : (b.kernel x : ℂ) = ∑ i, b.lamp i x := by
  rw [Fintype.sum_prod_type, kernel, Complex.sq_norm, ← Complex.mul_conj, line, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [phase, lamp, freq, index]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma lamp_diag (i : Fin b.n) (x : ℝ) : b.lamp (i, i) x = 1 := by simp [lamp, freq, index, phase_zero]

open intervalIntegral

lemma lamp_off (i : b.J) (h : i.1 ≠ i.2) :
    ∫ x in -b.L..b.L, b.lamp i x = 0 := by
  have hi : b.index i ≠ 0 := sub_ne_zero.mpr (fun q => h (Fin.ext (Nat.cast_injective q)))
  have hf : b.freq i ≠ 0 := mul_ne_zero hi (div_pos Real.pi_pos b.hl).ne'
  let c := b.freq i * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hf) Complex.I_ne_zero
  have el : b.lamp i = fun x : ℝ => Complex.exp (c*x) := by
    funext x
    simp [lamp, phase, c, mul_right_comm (b.freq i : ℂ)]
  rw [el, integral_exp_mul_complex hc]
  refine div_eq_zero_iff.mpr (.inl (sub_eq_zero.mpr ?_))
  let k : ℤ := i.1.val - (i.2.val:ℤ)
  have eq : c * b.L = c * ↑(-b.L) + k * (2 * ↑π * Complex.I) := by
    have hl := Complex.ofReal_ne_zero.mpr b.hl.ne'
    unfold c freq index k
    push_cast
    field_simp
    ring
  rw [eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma lamp_integral (i : b.J) (r : ℝ) :
    (∫ x in -b.L..b.L, b.lamp i (x+r)) = if i.1 = i.2 then 2*(b.L:ℂ) else 0 := by
  rcases i with ⟨i, j⟩
  change _ = if i = j then _ else _
  split
  next h =>
    subst j
    simp only [lamp_diag, integral_const, sub_neg_eq_add, Complex.real_smul,
      Complex.ofReal_add, mul_one, two_mul]
  next h =>
    simp only [lamp_add, integral_mul_const, lamp_off b (i, j) h, zero_mul]

lemma kernel_integral (r : ℝ) : (∫ x in -b.L..b.L, b.kernel (x+r)) = b.mass := by
  apply Complex.ofReal_injective
  rw [← integral_ofReal]
  simp_rw [b.kernel_sum]
  rw [integral_finsetSum, Fintype.sum_prod_type]
  · simp_rw [lamp_integral]
    simp [mass, mul_comm _ (b.n:ℂ)]
  · exact fun i _ => ((b.lamp_cont i).comp (continuous_id.add continuous_const)).intervalIntegrable _ _

lemma kernel_mass : (∫ x in -b.L..b.L, b.kernel x) = b.mass := by simpa using b.kernel_integral 0

lemma kernel_decay {x : ℝ} (h : |x| ≤ b.L) : x^2 * b.kernel x ≤ b.L^2 := by
  let θ := π / b.L * x
  have hl := b.hl
  have hπ := Real.pi_pos
  have two : |(2:ℝ)| = 2 := by norm_num
  have ht : |θ / 2| ≤ π / 2 := by
    rw [abs_div, two, abs_mul, abs_of_pos (div_pos hπ hl)]
    field_simp
    exact h
  have hs := Real.mul_abs_le_abs_sin ht
  have he : 2 / π * |θ / 2| = |x| / b.L := by
    rw [abs_div, two, abs_mul, abs_of_pos (div_pos hπ hl)]
    field_simp
  rw [he] at hs
  have hp : 2 * (|x| / b.L) ≤ ‖phase θ - 1‖ := by
    rw [phase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, two]
    rarith [hs]
  have hg : b.line x * (phase θ - 1) = phase θ ^ b.n - 1 := by
    rw [line, Fin.sum_univ_eq_sum_range]
    exact geom_sum_mul ..
  have q : ‖b.line x‖ * (2 * (|x| / b.L)) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans ?_
    rw [← norm_mul, hg]
    exact (norm_sub_le ..).trans (by rw [norm_pow, phase_norm, one_pow, norm_one]; norm_num)
  have q : |x| * ‖b.line x‖ ≤ b.L := by
    field_simp at q
    rarith [q]
  rw [kernel, ← sq_abs x, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) q _

/-! ## Coefficient bounds -/

def raw (f : ℝ → ℝ) (i : b.J) : ℂ := ∫ x in -b.L..b.L, f x * b.lamp i x
def coef (f : ℝ → ℝ) (i : b.J) := b.raw f i / b.mass

variable {f : ℝ → ℝ} {M : ℝ}

lemma reproducer (hf : Continuous f) (r : ℝ) :
    (∑ i, b.raw f i * b.lamp i r) = (∫ x in -b.L..b.L, f x * b.kernel (x+r) : ℝ) := by
  rw [← integral_ofReal]
  simp_rw [raw, ← integral_mul_const]
  rw [← integral_finsetSum]
  · refine integral_congr fun x _ => ?_
    rw [Complex.ofReal_mul, kernel_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [lamp_add, mul_assoc]
  · intro i _
    exact (((Complex.continuous_ofReal.comp hf).mul (b.lamp_cont i)).mul
      continuous_const).intervalIntegrable _ _

lemma reproducer_bound (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) (r : ℝ) :
    ‖∑ i, b.raw f i * b.lamp i r‖ ≤ M * b.mass := by
  have c : Continuous fun x => M * b.kernel (x+r) :=
    continuous_const.mul (b.kernel_cont.comp (continuous_id.add continuous_const))
  rw [b.reproducer hf, Complex.norm_real, ← b.kernel_integral r, ← integral_const_mul]
  refine norm_integral_le_of_norm_le b.order (Eventually.of_forall (fun x _ => ?_))
    (c.intervalIntegrable _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (b.kn _)]
  exact mul_le_mul_of_nonneg_right (hM x) (b.kn _)

lemma bessel (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) :
    ∑ i, ‖b.raw f i‖^2 ≤ M * (M * b.mass) * (2*b.L) := by
  have eq : ((∑ i, ‖b.raw f i‖^2 : ℝ) : ℂ) =
      ∫ x in -b.L..b.L, f x * conj (∑ i, b.raw f i * b.lamp i (-x)) := by
    simp_rw [map_sum, map_mul, lamp_conj, neg_neg, Finset.mul_sum]
    rw [Complex.ofReal_sum, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, ← Complex.mul_conj, raw, ← integral_mul_const]
      exact integral_congr fun _ _ => by rw [mul_assoc, mul_comm (b.lamp ..)]
    · exact fun i _ => ((Complex.continuous_ofReal.comp hf).mul
        (continuous_const.mul (b.lamp_cont i))).intervalIntegrable _ _
  refine (Real.le_norm_self _).trans ?_
  rw [← Complex.norm_real, eq, show 2*b.L = |b.L - -b.L| by
      rw [abs_of_nonneg (sub_nonneg.mpr b.order)]; rarith]
  refine norm_integral_le_of_norm_le_const fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_conj]
  exact mul_le_mul (hM x) (b.reproducer_bound hf hM _) (norm_nonneg _)
    ((abs_nonneg _).trans (hM x))

lemma coeff_bound (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) :
    ∑ i, ‖b.coef f i‖ ≤ Real.sqrt b.n * M := by
  simp only [coef, norm_div, Complex.norm_real, Real.norm_of_nonneg b.mp.le, ← Finset.sum_div]
  rw [div_le_iff₀ b.mp]
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    ((abs_nonneg _).trans (hM 0))) b.mp.le)
  have q := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) (fun i => ‖b.raw f i‖)
  simp [J] at q
  refine q.trans ((mul_le_mul_of_nonneg_left (b.bessel hf hM) (by positivity)).trans ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt b.np.le]
  unfold mass; rarith

/-! ## Fejér approximation -/

lemma sum_coef (hf : Continuous f) :
    (∑ i, (b.coef f i).re) = (∫ x in -b.L..b.L, f x * b.kernel x) / b.mass := by
  have q := b.reproducer hf 0
  simp only [lamp_zero, mul_one, add_zero] at q
  rw [← Complex.re_sum]
  simp only [coef, ← Finset.sum_div, q, ← Complex.ofReal_div, Complex.ofReal_re]

def width (r : ℝ) := 2 * (1 + (r^2)⁻¹)

lemma width_pos (r : ℝ) : 0 < width r := by unfold width; positivity

lemma tail {r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) (h : |x| ≤ b.L) :
    2 * b.kernel x ≤ width r * b.L^2 * (1 / (1+x^2)) := by
  have h₁ : r^2 ≤ x^2 := (pow_le_pow_left₀ hr.le hx 2).trans (sq_abs _).le
  have h₂ : b.kernel x ≤ (r^2)⁻¹ * b.L^2 :=
    (le_inv_mul_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right h₁ (b.kn _)).trans (b.kernel_decay h))
  rw [width, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  rarith [h₂, b.kernel_decay h]

lemma approx (hf : Continuous f) (h : ∀ x, |f x| ≤ 1)
    {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) (locality : ∀ x, |x| ≤ r → |f x - f 0| ≤ δ)
    (scale : width r * b.L * π ≤ δ * b.n) :
    |(∑ i, (b.coef f i).re) - f 0| ≤ 2*δ := by
  rw [b.sum_coef hf, div_sub' b.mp.ne', abs_div, abs_of_pos b.mp, div_le_iff₀ b.mp]
  have c := b.kernel_cont
  have W := width_pos r
  have ct : Continuous (fun x : ℝ => width r * b.L^2 * (1/(1+x^2))) := by
    fun_prop (disch := intro; positivity)
  have ck : Continuous (fun x => δ * b.kernel x) := continuous_const.mul c
  calc
    _ = ‖∫ x in -b.L..b.L, (f x - f 0) * b.kernel x‖ := by
      simp_rw [sub_mul]
      rw [integral_sub, integral_const_mul, kernel_mass, mul_comm (f 0)]
      · rfl
      · exact (hf.mul c).intervalIntegrable _ _
      · exact (continuous_const.mul c).intervalIntegrable _ _
    _ ≤ ∫ x in -b.L..b.L, δ * b.kernel x + width r * b.L^2 * (1/(1+x^2)) := by
      refine norm_integral_le_of_norm_le b.order (.of_forall fun x hx => ?_)
        ((ck.add ct).intervalIntegrable _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (b.kn _)]
      rcases le_total |x| r with q|q
      · exact (mul_le_mul_of_nonneg_right (locality x q) (b.kn _)).trans
          (le_add_of_nonneg_right (by positivity))
      · have ht := b.tail hr q (abs_le.mpr ⟨hx.1.le, hx.2⟩)
        have h' : |f x - f 0| ≤ 2 := by rarith [abs_sub (f x) (f 0), h x, h 0]
        rarith [ht, h'*(b.kn x), hd*(b.kn x)]
    _ ≤ _ := by
      rw [integral_add (ck.intervalIntegrable _ _) (ct.intervalIntegrable _ _), integral_const_mul,
        kernel_mass, integral_const_mul, integral_one_div_one_add_sq, Real.arctan_neg]
      have hπ := Real.arctan_lt_pi_div_two b.L
      unfold mass
      rarith [scale*b.hl, hπ*W*(sq_nonneg b.L), hd*b.hl*b.np]

/-! ## Sliding window -/

open MeasureTheory in
lemma shift_integral {F : ℝ → ℂ} (hc : Continuous F)
    (supp : ∀ x, b.L/2 ≤ |x| → F x = 0) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ b.L/2) :
    (∫ x in -b.L..b.L, F (x+d)) = (∫ x in -b.L..b.L, F x) := by
  have z (a : ℝ) (h : ∀ x, a ≤ x → x ≤ a+d → b.L/2 ≤ |x|) :
      (∫ x in a..a+d, F x) = 0 := by
    rw [← intervalIntegral.integral_zero (μ := volume) (a := a) (b := a+d)]
    apply integral_congr
    rw [uIcc_of_le (by rarith [hd] : a ≤ a+d)]
    exact fun x hx => supp x (h x hx.1 hx.2)
  have adj (y : ℝ) := integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-b.L) y) (hc.intervalIntegrable y (b.L+d))
  have e := (adj (-b.L+d)).trans (adj b.L).symm
  rw [z (-b.L) (fun x _ h => by rarith [h, hd', neg_le_abs x]),
    z b.L (fun x h _ => by rarith [h, b.hl, le_abs_self x]), add_zero, zero_add] at e
  rw [integral_comp_add_right]
  exact e

lemma shift_coef (hf : Continuous f)
    (supp : ∀ x, b.L/2 ≤ |x| → f x = 0) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ b.L/2) (i : b.J) :
    b.coef f i * b.lamp i (-d) = b.coef (fun x => f (x+d)) i := by
  have eq := b.shift_integral (F := fun x => f x * b.lamp i x)
    ((Complex.continuous_ofReal.comp hf).mul (b.lamp_cont i)) (fun x hx => by simp [supp x hx]) hd hd'
  rw [coef, coef, div_mul_eq_mul_div]
  congr 1
  rw [raw, ← eq, ← integral_mul_const, raw]
  exact integral_congr fun x _ => by rw [mul_assoc, ← lamp_add, add_neg_cancel_right]

lemma sub_coef {g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (i : b.J) :
    b.coef f i - b.coef g i = b.coef (fun x => f x - g x) i := by
  simp only [coef, raw, Complex.ofReal_sub, sub_mul]
  rw [integral_sub, sub_div]
  · exact ((Complex.continuous_ofReal.comp hf).mul (b.lamp_cont i)).intervalIntegrable _ _
  · exact ((Complex.continuous_ofReal.comp hg).mul (b.lamp_cont i)).intervalIntegrable _ _

def mask (x : ℝ) := max 0 (min (2 - 4*|x| / b.L) 1)
lemma mask_cont : Continuous b.mask := by unfold mask; fun_prop

lemma mask_le (x : ℝ) : |b.mask x| ≤ 1 := by
  rw [mask, abs_of_nonneg (le_max_left ..)]
  exact max_le zero_le_one (min_le_right ..)

lemma mask_off {x : ℝ} (h : b.L/2 ≤ |x|) : b.mask x = 0 :=
  max_eq_left ((min_le_left ..).trans (sub_nonpos.mpr ((le_div_iff₀ b.hl).mpr (by rarith [h]))))

lemma mask_on {x : ℝ} (h : |x| ≤ b.L/4) : b.mask x = 1 := by
  have h' : 4*|x| / b.L ≤ 1 := (div_le_iff₀ b.hl).mpr (by rarith [h])
  rw [mask, min_eq_right (by rarith [h']), max_eq_right zero_le_one]

lemma mask_lip (x y : ℝ) : |b.mask x - b.mask y| ≤ 4 * |x-y| / b.L := by
  have hl := b.hl
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simp; positivity)
    ((abs_min_sub_min_le_max ..).trans (max_le ?_ (by simp; positivity))))
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, ← mul_sub,
    abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_abs_sub_abs_le_abs_sub x y) (by norm_num)) hl.le

def crop (u : Path ℝ) (s x : ℝ) := u (s+x) * b.mask x

def env (u : Path ℝ) (s : ℝ) := b.coef (b.crop u s)

lemma crop_cont (u : Path ℝ) (s : ℝ) : Continuous (b.crop u s) :=
  (u.continuous.comp (continuous_const.add continuous_id)).mul b.mask_cont

lemma env_cont (u : Path ℝ) (i : b.J) : Continuous (fun s => b.env u s i) := by
  have m := b.mask_cont
  have l := b.lamp_cont i
  unfold env coef raw crop
  refine Continuous.div_const (continuous_parametric_intervalIntegral_of_continuous' ?_ _ _) _
  unfold Function.uncurry
  fun_prop

lemma crop_le {u : Path ℝ} (hu : ‖u‖ ≤ M) (s x : ℝ) : |b.crop u s x| ≤ M := by
  rw [crop, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (b.mask_le x)).trans ((u.norm_coe_le_norm _).trans hu)

lemma env_bound {u : Path ℝ} (hu : ‖u‖ ≤ M) (s : ℝ) :
    ∑ i, ‖b.env u s i‖ ≤ Real.sqrt b.n * M :=
  b.coeff_bound (b.crop_cont ..) (b.crop_le hu s)

lemma env_shift {u : Path ℝ} (hu : ‖u‖ ≤ 1) {d : ℝ} (hd : 0 ≤ d) (s : ℝ) :
    ∑ i, ‖b.env u (s+d) i - b.env u s i * b.lamp i (-d)‖ ≤ Real.sqrt b.n * (4*d / b.L) := by
  rcases le_total (b.L/2) d with h|h
  · refine (Finset.sum_le_sum (fun i _ => norm_sub_le ..)).trans ?_
    simp only [norm_mul, lamp_norm, mul_one, Finset.sum_add_distrib]
    refine (add_le_add (b.env_bound hu _) (b.env_bound hu _)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ b.hl).mpr (by rarith [h])) (Real.sqrt_nonneg _)
  · have shift := b.shift_coef (b.crop_cont u s)
      (fun x hx => by rw [crop, b.mask_off hx, mul_zero]) hd h
    have hc : Continuous (fun x => b.crop u s (x+d)) :=
      (b.crop_cont u s).comp (continuous_id.add continuous_const)
    simp_rw [env, shift, b.sub_coef (b.crop_cont u (s+d)) hc]
    apply b.coeff_bound ((b.crop_cont u (s+d)).sub hc)
    intro x
    change |b.crop u _ _ - b.crop u _ _| ≤ _
    rw [crop, crop, add_assoc, add_comm d x, ← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ((u.norm_coe_le_norm _).trans hu)).trans ?_
    exact (b.mask_lip ..).trans (by rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg hd])

lemma env_sum {u : Path ℝ} (hu : ‖u‖ ≤ 1)
    {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) (len : r ≤ b.L/4)
    (scale : width r * b.L * π ≤ δ * b.n)
    (locality : ∀ s t, |t-s| ≤ r → |u t - u s| ≤ δ) (s : ℝ) :
    |(∑ i, (b.env u s i).re) - u s| ≤ 2*δ := by
  have h0 : b.crop u s 0 = u s := by
    rw [crop, add_zero, b.mask_on ((by simpa using hr.le : |(0:ℝ)| ≤ r).trans len), mul_one]
  rw [← h0]
  refine b.approx (b.crop_cont ..) (b.crop_le hu s) hr hd (fun x hx => ?_) scale
  rw [h0, crop, b.mask_on (hx.trans len), mul_one]
  exact locality _ _ (by simpa using hx)

lemma env_le {u : Path ℝ} (hu : ‖u‖ ≤ M) (s : ℝ) (i : b.J) :
    ‖b.env u s i‖ ≤ Real.sqrt b.n * M :=
  (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (b.env_bound hu s)

lemma env_modest {u : Hy (Path ℝ)} (hu : Ev (‖u‖ ≤ 1)) (s : Hy ℝ) (i : b.J) :
    Modest (b.env u s i) :=
  ⟨_, mul_pos (Real.sqrt_pos.mpr b.np) zero_lt_one, hu.mono fun h => b.env_le h s i⟩

/-! ## Assembling the payment -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma tone_le {u : Path ℝ} (hu : ‖u‖ ≤ M) (i : b.J) (x : E × E) (s : ℝ) :
    ‖proj x (b.env u s i)‖ ≤ 2 * ‖x‖ * (Real.sqrt b.n * M) :=
  (proj_norm ..).trans (mul_le_mul_of_nonneg_left (b.env_le hu s i) (by positivity))

def tone (u : Path ℝ) (i : b.J) (x : E × E) : Path E :=
  .ofNormedAddCommGroup _ ((proj_cont _).comp (b.env_cont u i)) _
    (b.tone_le (u := u) le_rfl i x)

def packet (u : Path ℝ) (x : b.J → E × E) := ∑ i, b.tone u i (x i)

def frozen (u : Path ℝ) (x : b.J → E × E) (s : ℝ) :=
  ∑ i, carrier s (b.freq i) (x i) (b.env u s i)

lemma packet_modest {u : Hy (Path ℝ)} (hu : Ev (‖u‖ ≤ 1)) (x : b.J → E × E) :
    Modest (b.packet u x) := by
  refine Modest.sum _ fun i _ => ⟨2 * ‖x i‖ * (Real.sqrt b.n * 1) + 1, by positivity,
    hu.mono fun h => path_le.mpr (fun s => ?_)⟩
  exact (b.tone_le h i _ _).trans (by rarith)

def loss := Real.sqrt b.n / b.L

lemma off_frozen {u : Path ℝ} (hu : ‖u‖ ≤ 1) (x : b.J → E × E) {B c : ℝ} (hB : 0 < B)
    (hx : ∀ i, ‖x i‖ ≤ B) (hc : 0 < c) (s : ℝ) :
    Future c (b.packet u x) (b.frozen u x s) s (8 * B * c⁻¹ * b.loss) := by
  intro t ht
  rw [packet, frozen, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.sum_apply,
    ← Finset.sum_sub_distrib]
  have es := b.env_shift hu (sub_nonneg.mpr ht) s
  rw [add_sub_cancel] at es
  calc
    _ ≤ 2 * B * ∑ i, ‖b.env u t i - b.env u s i * b.lamp i (-(t-s))‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => ?_))
      change ‖proj _ _ - proj _ _‖ ≤ _
      rw [← proj_sub, lamp, mul_neg, neg_mul]
      exact (proj_norm ..).trans (mul_le_mul_of_nonneg_right (by rarith [hx i]) (norm_nonneg _))
    _ ≤ 8 * B * b.loss * (t-s) := by
      refine (mul_le_mul_of_nonneg_left es (by positivity)).trans ?_
      simp only [loss, div_eq_mul_inv]
      rarith
    _ ≤ _ := by
      have hl : 0 < 8 * B * b.loss :=
        mul_pos (by positivity) (div_pos (Real.sqrt_pos.mpr b.np) b.hl)
      rarith [hl * lin_le_exp hc (t-s)]

/-- The band size in frequencies can be chosen first, and then
carrier loss made arbitrarily small. -/
lemma choose_band (r : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ K, ∀ η > 0, ∃ b : Band, (∀ i, |b.freq i| ≤ K) ∧
      r ≤ b.L/4 ∧ width r * b.L * π ≤ δ * b.n ∧ b.loss ≤ η := by
  let k := width r * π / δ
  have kp : 0 < k := div_pos (mul_pos (width_pos r) Real.pi_pos) hd
  refine ⟨π*k, fun η he => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4*r*k) ((k/η)^2))
  have hn₁ := lt_of_le_of_lt (le_max_left ..) hn
  have hn₂ := lt_of_le_of_lt (le_max_right ..) hn
  have np := (sq_nonneg _).trans_lt hn₂
  let b : Band := ⟨n, Nat.cast_pos.mp np, n / k, div_pos np kp⟩
  refine ⟨b, fun i => (b.freq_bound i).trans ?_, ?_, ?_, ?_⟩
  · dsimp [b]; field_simp; exact le_rfl
  · dsimp [b]; rarith [(le_div_iff₀ kp).mpr hn₁.le]
  · dsimp [b, k]; have := width_pos r; field_simp; exact le_rfl
  · have h : k/η ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hn₂.le
    dsimp [b, loss]
    field_simp
    rarith [((div_le_iff₀ he).mp h)*(Real.sqrt_nonneg (n:ℝ)), (Real.sq_sqrt np.le)*η]

end Band

lemma UniformPath.radius {u : Hy (Path ℝ)} (h : UniformPath u) {δ : ℝ} (hd : 0 < δ) :
    ∃ r > 0, Ev (∀ s t, |t-s| ≤ r → |u t - u s| ≤ δ) := by
  apply castBack
  intro d hq
  exact ev_forall.mpr fun s => ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    (h s t (hq.tiny.squeeze ht)).norm.le hd

namespace Setup

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

lemma single (S : Setup X Y) : S.Single := by
  intro g hg y u hu uh e he
  let δ := e / (4*(‖y‖ + 1))
  have hd : 0 < δ := by unfold δ; positivity
  have ea : 2*δ*‖y‖ ≤ e/2 := by unfold δ; field_simp; rarith
  obtain ⟨r, hr, hl⟩ := uh.radius hd
  obtain ⟨K, hK⟩ := Band.choose_band r hd
  obtain ⟨B, hB, bank⟩ := S.bank hg y K
  let D := 8 * B * S.rate⁻¹
  have hD : 0 < D := mul_pos (by positivity) (inv_pos.mpr S.rate_pos)
  have cp := mul_pos S.cost_pos hD
  obtain ⟨b, freq, len, scale, loss⟩ := hK _ (div_pos (half_pos he) cp)
  choose x hx wave using fun i => bank _ (freq i)
  have mv := b.packet_modest hu x
  refine ⟨_, mv, fun s hs => ?_⟩
  have bill := Bill.sum Finset.univ fun i _ => wave i s hs _ (b.env_modest hu s i)
  simp only [← Finset.sum_smul, Finset.sum_const_zero] at bill
  have off : Ev (Future S.rate (b.packet u x) (b.frozen u x s) s (D*b.loss)) :=
    hu.mono fun h => b.off_frozen h x hB hx S.rate_pos s
  refine ((bill.swap mv off).aim (e' := e/2) (Fits.of_le ?_)).mono
    (by rarith [(le_div_iff₀ cp).mp loss])
  filter_upwards [hu, hl] with _ hu hl
  rw [← sub_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_right (b.env_sum hu hr hd len scale hl s) (norm_nonneg _)).trans ea

end Setup

theorem makeSolver : Solver where
  solve M c p works hp tiny := by
    let S : Setup _ _ := ⟨M, c, works, p, hp, near_zero_iff.mpr tiny⟩
    exact S.solution (S.solvent_improves (S.solvent S.single))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Seam.Pace.makeSolver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace
