module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Jensen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Circular logarithm integrals

Proof of `Jensen`. For the Fourier calculation we factor out the
regularized maximum, leaving the universal log kernel for an interior
point of the disk. For this kernel we do the integral first over ℝ and
pass it to K by rendering. The resulting disk powers also render well
on the closed disk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.JensenProof

set_option autoImplicit false

noncomputable section

open Ultra ZoomCalc
open scoped ComplexConjugate Real

/-! ## Interior log on an ordinary circle

For the log of the modulus of `1-z exp(iθ)` the log series suffices;
we record it in a form where we can also pass to K. There is no
uniformity requirement on the convergence of this series. -/

section RealIntegral

def power (z : ℂ) (j : ℤ) : ℂ :=
  if 0 ≤ j then z ^ j.natAbs else conj (z ^ j.natAbs)

lemma cast_abs (j : ℤ) : |(j : ℝ)| = j.natAbs := by
  rw [Nat.cast_natAbs, Int.cast_abs]

def cis (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

def coreR (z : ℂ) (t : ℝ) : ℝ :=
  Real.log (Complex.normSq (1 - z * cis t)) / 2

def term (z : ℂ) (j : ℤ) (n : ℕ) (t : ℝ) : ℂ :=
  -(cis (↑((n : ℤ) - j) * t) * z ^ n + cis (↑((-(n : ℤ)) - j) * t) * conj (z ^ n)) / (2 * n)

lemma norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma cis_add (u t : ℝ) : cis (u + t) = cis u * cis t := by
  unfold cis; rw [Complex.ofReal_add, add_mul, Complex.exp_add]

lemma conj_cis (t : ℝ) : conj (cis t) = cis (-t) := by
  simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]

lemma cis_mul (n : ℕ) (t : ℝ) : cis (n * t) = cis t ^ n := by
  simp only [cis, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc, Complex.exp_nat_mul]

lemma term_series {z : ℂ} (hz : ‖z‖ < 1) (j : ℤ) (t : ℝ) :
    HasSum (fun n => term z j n t) (cis (-(j * t)) * coreR z t) := by
  have ht : ‖z * cis t‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hz
  have hs := Complex.hasSum_taylorSeries_neg_log ht
  have sum := ((hs.add (hs.map (starRingEnd ℂ) Complex.continuous_conj)).div_const (-2)).mul_left
    (cis (-(j * t)))
  rw [Complex.add_conj, Complex.neg_re, Complex.log_re] at sum
  have e : (coreR z t : ℂ) =
      ((2 * -Real.log ‖1 - z * cis t‖ : ℝ) : ℂ) / (-2) := by
    rw [coreR, Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  rw [e]
  refine sum.congr_fun (fun n => ?_)
  simp only [term, Function.comp_apply, map_div₀, map_natCast, Int.cast_sub,
    Int.cast_natCast, Int.cast_neg]
  rw [sub_mul, sub_mul, neg_mul, sub_eq_add_neg, sub_eq_add_neg,
    cis_add, cis_add, ← conj_cis ((n : ℝ) * t), cis_mul,
    mul_pow, map_mul]
  rw [div_eq_mul_inv, mul_inv_rev] -- denominator 2 * n
  ring

lemma term_bound (z : ℂ) (j : ℤ) (n : ℕ) (t : ℝ) :
    ‖term z j n t‖ ≤ ‖z‖^n := by
  by_cases h : n = 0
  · simp [term, h]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [term, norm_div, norm_neg, norm_mul (2 : ℂ), Complex.norm_ofNat,
    Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_cis, norm_cis, Complex.norm_conj, norm_pow, one_mul,
    ← mul_two]
  gcongr
  exact le_mul_of_one_le_right (by norm_num) h1

open intervalIntegral

lemma int_cis (j : ℤ) :
    (∫ t in (0 : ℝ)..2 * π, cis (j * t)) = if j = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h, cis, integral_const]
  rw [ite_eq_right h]
  have e (t : ℝ) : cis (j * t) = Complex.exp ((j * Complex.I) * t) := by
    rw [cis, Complex.ofReal_mul, Complex.ofReal_intCast, mul_right_comm]
  simp only [e]
  have hj : (j : ℂ) ≠ 0 := by exact_mod_cast h
  rw [integral_exp_mul_complex (mul_ne_zero hj Complex.I_ne_zero),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_right_comm, mul_assoc (j : ℂ), Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

lemma int_term (z : ℂ) (j : ℤ) (n : ℕ) :
    (∫ t in (0 : ℝ)..2 * π, term z j n t) =
      if n = j.natAbs then -(((2 * π : ℝ) : ℂ) * power z j) / (2 * n) else 0 := by
  have hi (m : ℤ) (w : ℂ) : IntervalIntegrable (fun t => cis (m * t) * w)
      MeasureTheory.volume 0 (2 * π) := by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold cis
    fun_prop
  unfold term
  rw [integral_div, integral_neg, integral_add (hi _ _) (hi _ _),
    integral_mul_const, integral_mul_const, int_cis, int_cis]
  by_cases h : n = j.natAbs
  swap
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h, zero_mul, zero_mul,
      zero_add, neg_zero, zero_div]
  rw [ite_eq_left h]
  by_cases h0 : n = 0
  · simp only [h0, Nat.cast_zero, mul_zero, div_zero]
  subst n
  by_cases hj : 0 ≤ j
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), zero_mul, add_zero, power, ite_eq_left hj]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_mul, zero_add, power, ite_eq_right hj]

lemma coreR_integral {z : ℂ} (hz : ‖z‖ < 1) (j : ℤ) :
    (2 * π)⁻¹ • (∫ t in (0 : ℝ)..2 * π, cis (-(j * t)) * coreR z t) =
      (-(2 * |(j : ℝ)|)⁻¹) • power z j := by
  have hs : HasSum (fun n => ∫ t in (0 : ℝ)..2 * π, term z j n t)
      (∫ t in (0 : ℝ)..2 * π, cis (-(j * t)) * coreR z t) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ => ‖z‖ ^ n) ?_ ?_ ?_ ?_ ?_
    · intro n
      refine Continuous.aestronglyMeasurable ?_
      unfold term cis
      fun_prop
    · exact fun n => .of_forall fun t _ => term_bound z j n t
    · exact .of_forall fun t _ => summable_geometric_of_lt_one (norm_nonneg _) hz
    · exact intervalIntegrable_const
    · exact .of_forall fun t _ => term_series hz j t
  have e := hs.unique (hasSum_single j.natAbs (fun n hn => by rw [int_term, ite_eq_right hn]))
  rw [e, int_term, ite_eq_left rfl, cast_abs]
  rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_neg,
    Complex.ofReal_inv, Complex.ofReal_mul (2 : ℝ) (j.natAbs : ℝ),
    Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have h : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← mul_div_assoc, mul_neg, ← mul_assoc, inv_mul_cancel₀ h, one_mul,
    neg_div, div_eq_mul_inv, neg_mul, mul_comm]

end RealIntegral

section RealPower

lemma norm_power (z : ℂ) (j : ℤ) : ‖power z j‖ = ‖z‖ ^ j.natAbs := by
  unfold power
  split
  · exact norm_pow ..
  rw [Complex.norm_conj, norm_pow]

lemma lip_power {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (j : ℤ) :
    ‖power z j - power w j‖ ≤ |(j : ℝ)| * ‖z - w‖ := by
  have h (n : ℕ) : ‖z ^ n - w ^ n‖ ≤ n * ‖z - w‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← sub_add_sub_cancel _ (w ^ n * z), ← sub_mul, ← mul_sub,
        Nat.cast_succ, add_mul, one_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans ih
      · rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
  rw [cast_abs, power, power]
  split
  · exact h _
  rw [← map_sub, Complex.norm_conj]
  exact h _

lemma power_polar {z : ℂ} (hz : 0 < ‖z‖) (j : ℤ) :
    Real.exp (|(j : ℝ)| * Real.log ‖z‖) • cis (j * z.arg) = power z j := by
  have e : (↑‖z‖ : ℂ) * cis z.arg = z := Complex.norm_mul_exp_arg_mul_I z
  rw [cast_abs, Real.exp_nat_mul, Real.exp_log hz, Complex.real_smul,
    Complex.ofReal_pow]
  have ep (n : ℕ) : (↑‖z‖ : ℂ) ^ n * cis (n * z.arg) = z ^ n := by
    rw [cis_mul, ← mul_pow, e]
  rw [power]
  split
  next h =>
    have c : (j : ℝ) = j.natAbs := (abs_of_nonneg (by exact_mod_cast h)).symm.trans (cast_abs _)
    rw [c, ep]
  next h =>
    have c : -(j : ℝ) = j.natAbs :=
      (abs_of_neg (by exact_mod_cast lt_of_not_ge h)).symm.trans (cast_abs _)
    rw [← ep, map_mul, map_pow, Complex.conj_ofReal, conj_cis, ← c, neg_mul, neg_neg]

end RealPower

section Field
variable [Zoom]

lemma abs_smul (r : K) (z : KC) : (r • z).abs = |r| * z.abs := by
  rw [KC.smul_def, KC.abs_mul, KC.abs_ofK]

lemma phase_congr {k t u : K} (hk : IntK k) (h : KC.phase t = KC.phase u) :
    KC.phase (k * t) = KC.phase (k * u) := by
  have w (x) : KC.wave (x / (2 * K.pi)) = KC.phase x := by
    rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')]
  rw [← w, ← w u, KC.wave_eq_wave_iff] at h
  rw [← w, ← w (k * u), KC.wave_eq_wave_iff, mul_div_assoc, mul_div_assoc,
    ← mul_sub]
  exact hk.mul h

/-! ## Rendering disk powers -/

lemma polar {z : KC} {k θ : K} (hz : z ≠ 0)
    (h : z = z.abs • KC.phase θ) (hk : IntK k) :
    discMode z k = K.exp (|k| * K.log z.abs) • KC.phase (k * θ) := by
  unfold discMode
  dsimp only
  rw [ite_eq_right hz]
  by_cases e : k = 0
  · rw [ite_eq_left e, e, abs_zero, zero_mul, zero_mul, KC.phase_zero, K.exp_zero, one_smul]
  rw [ite_eq_right e]
  refine congrArg (_ • ·) (phase_congr hk ?_)
  have sc := (KC.abs_pos.mpr hz).ne'
  exact smul_right_injective _ sc
    ((Classical.epsilon_spec (show ∃ θ, z = z.abs • KC.phase θ from ⟨_, h⟩)).symm.trans h)

lemma mode_polar {r k : K} (hr : 0 < r) (hk : IntK k) (θ : K) :
    discMode (r • KC.phase θ) k = K.exp (|k| * K.log r) • KC.phase (k * θ) := by
  have ha : (r • KC.phase θ).abs = r := by
    rw [abs_smul, KC.abs_phase, mul_one, abs_of_pos hr]
  have hz : r • KC.phase θ ≠ 0 := KC.abs_pos.mp (ha.symm ▸ hr)
  rw [polar hz (θ := θ) (by rw [ha]) hk, ha]

lemma mode_neg (z : KC) (k : K) :
    discMode z (-k) = conj (discMode z k) := by
  simp only [discMode, neg_eq_zero, abs_neg, neg_mul]
  split
  · rw [map_one]
  split
  · rw [map_zero]
  rw [KC.smul_def, KC.smul_def, map_mul, KC.conj_ofK, KC.conj_phase]

lemma reads_small {x : Hy ℝ} {w : Hy ℂ} (hx : Reads (0 : K) x) (h : Ev (‖w‖ ≤ x)) :
    Reads (0 : KC) w := by
  have flat := reads_zero_iff.mp hx
  rw [reads_kc_iff, KC.zero_re, KC.zero_im, reads_zero_iff, reads_zero_iff]
  exact ⟨flat.of_bound (.of_abs_le (h.mono fun e =>
    (Complex.abs_re_le_norm _).trans (e.trans (le_abs_self _)))),
    flat.of_bound (.of_abs_le (h.mono fun e =>
      (Complex.abs_im_le_norm _).trans (e.trans (le_abs_self _))))⟩

lemma readsK0 : Reads (0 : K) (↑(0 : ℤ)) := by
  simpa only [Int.cast_zero] using (Reads.intCast 0 : Reads (↑(0 : ℤ) : K) _)

/-- Rendering to K, even from a representative w slightly outside
the unit disk. The case z=0 uses decay from suppression by at least
one factor w. Otherwise we use polar coordinates; the K exponent is
nonpositive and consequently in the good domain of the exponential. -/
lemma reads_power {z : KC} {k : K} {w : Hy ℂ} {j : Hy ℤ}
    (hz : z.abs ≤ 1) (hw : Reads z w) (hj : Reads k (↑j)) :
    Reads (discMode z k) (power w j) := by
  by_cases hk : k = 0
  · rw [discMode]
    rw [ite_eq_left hk]
    have e : Ev (j = 0) := (hj.eq_int_iff readsK0).mp hk
    exact Reads.one.congr (e.mono fun e => by simp [e, power])
  by_cases h : z = 0
  · subst z
    rw [discMode]
    rw [ite_eq_right hk, ite_eq_left rfl]
    have ha : Reads (0 : K) ‖w‖ := by simpa only [KC.abs_zero] using hw.norm
    have ev := (ha.ev_lt .one zero_lt_one)
    have ne : Ev (j ≠ 0) := ev_not.mpr (mt (hj.eq_int_iff readsK0).mpr hk)
    refine reads_small ha ((ev.and ne).mono fun ⟨lt, nej⟩ => ?_)
    rw [norm_power]
    exact pow_le_of_le_one (norm_nonneg _) lt.le (by simpa)
  have marg : Moderate w.arg :=
    (Moderate.const π).of_bound (.of_abs_le (.of_forall
      ((Complex.abs_arg_le_pi _).trans (le_abs_self _))))
  obtain ⟨θ, hθ⟩ := marg.exists_value
  have pol := hw.eq (hw.norm.smul hθ.phase) (.of_forall (by
    intro
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]))
  have pos := KC.abs_pos.mpr h
  have nonpos : K.log z.abs ≤ 0 := by
    simpa only [K.log_one] using K.log_le_log pos hz
  have ok := ExpOK.of_nonpos (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg k) nonpos)
  rw [polar h pol ⟨j, hj⟩]
  exact (((hj.abs.mul (hw.norm.log pos.ne')).exp ok).smul (hj.mul hθ).phase).congr
    ((hw.norm.ev_pos pos).mono fun e => power_polar e _)

lemma mode_one {z : KC} (hz : z.abs ≤ 1) : discMode z 1 = z := by
  have h : Reads (1 : K) (↑(1 : ℤ)) := by
    simpa only [Int.cast_one] using (Reads.intCast 1 : Reads (↑(1 : ℤ) : K) _)
  exact (reads_power hz (.rep z) h).eq (.rep z) (.of_forall (by intro; simp [power]))

lemma rep_ball {z : KC} (h : z.abs ≤ 1) : ∃ x : Hy ℂ, Reads z x ∧ Ev (‖x‖ ≤ 1) := by
  obtain ⟨x, hx⟩ := exists_reads z
  have m := hx.norm.max .one
  rw [max_eq_right h] at m
  have inv := m.inv one_ne_zero
  rw [inv_one] at inv
  have sc := inv.smul hx
  rw [one_smul] at sc
  refine ⟨_, sc, .of_forall ?_⟩
  intro
  have hp : 0 < max ‖x‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, mul_one]
  exact le_max_left _ _

lemma mode_lip {k : K} (hk : IntK k) {z w : KC} (hz : z.abs ≤ 1) (hw : w.abs ≤ 1) :
    (discMode z k - discMode w k).abs ≤ |k| * (z - w).abs := by
  obtain ⟨j, hj⟩ := hk
  obtain ⟨x, hx, ex⟩ := rep_ball hz
  obtain ⟨y, hy, ey⟩ := rep_ball hw
  exact ((reads_power hz hx hj).sub (reads_power hw hy hj)).norm.le
    (hj.abs.mul (hx.sub hy).norm)
    ((ex.and ey).mono fun ⟨h1, h2⟩ => lip_power h1 h2 _)

omit [Zoom] in
lemma round_near {x : ℝ} {j : ℤ} (h : |x - j| < 1 / 2) : j = round x := by
  rw [round_eq]
  exact (Int.floor_eq_iff.mpr (by obtain ⟨h, g⟩ := abs_lt.mp h; constructor <;> linarith)).symm

lemma twoReads : Reads (2 : K) 2 := Reads.ofNat 2

lemma mode_lifts :
    LiftsOn (Function.uncurry discMode) ({z | z.abs ≤ 1} ×ˢ {k | IntK k}) := by
  refine ⟨fun x => power x.1 (round x.2), ?_⟩
  intro z hz x hx
  obtain ⟨j, hj⟩ := hz.2
  have h := (hx.snd.sub hj).abs
  rw [sub_self, abs_zero] at h
  have near := h.ev_lt (Reads.one.div twoReads two_ne_zero) (by norm_num)
  exact (reads_power hz.1 hx.fst hj).congr (near.mono fun e => congrArg _ (round_near e))

/-! ## Rendering the Fourier coefficient -/

def core (z : KC) (t : K) := K.log ((1 - z * KC.phase t).normSq) / 2

lemma core_pos {z : KC} (hz : z.abs < 1) (t) : (1 - z * KC.phase t).normSq ≠ 0 := by
  rw [Ne, KC.normSq_eq_zero, sub_eq_zero]
  intro e
  have h := congrArg KC.abs e
  rw [KC.abs_one, KC.abs_mul, KC.abs_phase, mul_one] at h
  exact hz.ne h.symm

omit [Zoom] in
lemma core_continuous {w : ℂ} (hw : ‖w‖ < 1) (j : ℤ) :
    Continuous (fun t : ℝ => cis (-(j * t)) * coreR w t) := by
  have ne (t) : Complex.normSq (1 - w * cis t) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero, sub_eq_zero]
    intro e
    have h := congrArg (‖·‖) e
    rw [norm_one, norm_mul, norm_cis, mul_one] at h
    exact hw.ne h.symm
  unfold coreR cis
  fun_prop (disch := exact ne)

lemma reads_scale {k : K} {j : Hy ℤ} (hj : Reads k (↑j)) :
    Reads (-(2 * |k|)⁻¹) (-(2 * |(j : ℝ)|)⁻¹) := by
  by_cases hk : k = 0
  · rw [hk, abs_zero, mul_zero, inv_zero, neg_zero]
    exact Reads.zero.congr (((hj.eq_int_iff readsK0).mp hk).mono fun e => by
      simp only [e, Int.cast_zero, abs_zero, mul_zero, inv_zero, neg_zero])
  exact ((twoReads.mul hj.abs).inv (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hk))).neg

lemma core_mode [RenderIntegrationTheory] {z : KC} (hz : z.abs < 1) {k : K} (hk : IntK k) :
    modeZ (fun t => KC.ofK (core z t)) k = (-(2 * |k|)⁻¹) • discMode z k := by
  obtain ⟨w, hw⟩ := exists_reads z
  obtain ⟨j, hj⟩ := hk
  have small := hw.norm.ev_lt .one hz
  have period := twoReads.mul Reads.pi_const
  have model : ModelsOn (fun t => KC.phase (-(k * t)) * KC.ofK (core z t))
      (fun t => cis (-(j * t)) * coreR w t) (boxZ 0 (2 * K.pi)).set :=
    fun t _ _ ht => (hj.mul ht).neg.phase.mul
      ((((Reads.one.sub (hw.mul ht.phase)).normSq.log
        (core_pos hz t)).div twoReads two_ne_zero).ofK)
  have int := reads_boxZ_k .zero period model
    (small.mono fun e => (core_continuous e _).intervalIntegrable ..)
  rw [modeZ, circleZ_eq_boxZ]
  exact ((period.inv (mul_ne_zero two_ne_zero K.pi_pos.ne')).smul int).eq
    ((reads_scale hj).smul (reads_power hz.le hw hj))
    (small.mono fun e => coreR_integral e _)

/-! ## The regularized maximum -/

lemma radius_zero (a b : KC) : ringRadius a b 0 = max a.abs b.abs := by
  rw [ringRadius, zero_pow (by decide : 2 ≠ 0), add_zero, add_zero,
    K.sqrt_sq (add_nonneg a.abs_nonneg b.abs_nonneg), K.sqrt_sq_eq_abs]
  rcases le_total a.abs b.abs with le | ge
  · rw [abs_of_nonpos (sub_nonpos.mpr le), max_eq_right le]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr ge), max_eq_left ge]
    ring

lemma radius_bounds (a b : KC) {h : K} (hh : h ≠ 0) :
    ringRadius a b 0 < ringRadius a b h ∧
    ringRadius a b h ≤ ringRadius a b 0 + |h| := by
  have aux (x : K) :
      K.sqrt (x ^ 2 + (0 : K) ^ 2) < K.sqrt (x ^ 2 + h ^ 2) ∧
      K.sqrt (x ^ 2 + h ^ 2) ≤ K.sqrt (x ^ 2 + (0 : K) ^ 2) + |h| := by
    rw [zero_pow (by decide : 2 ≠ 0), add_zero, K.sqrt_sq_eq_abs]
    constructor
    · rw [← not_le, K.sqrt_le_left (abs_nonneg _), sq_abs, not_le]
      exact lt_add_of_pos_right _ (sq_pos_of_ne_zero hh)
    · rw [K.sqrt_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _)),
        add_sq, sq_abs, sq_abs]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  have h₁ := aux (a.abs + b.abs)
  have h₂ := aux (a.abs - b.abs)
  constructor
  · exact div_lt_div_of_pos_right (add_lt_add h₁.1 h₂.1) zero_lt_two
  · unfold ringRadius
    exact (div_le_div_of_nonneg_right (add_le_add h₁.2 h₂.2) zero_le_two).trans_eq (by ring)

lemma radius_nn (a b : KC) : 0 ≤ ringRadius a b 0 := by
  rw [radius_zero]
  exact a.abs_nonneg.trans (le_max_left _ _)

lemma prod_le (a b : KC) : a.abs * b.abs ≤ ringRadius a b 0 ^ 2 := by
  rw [sq, radius_zero]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) b.abs_nonneg
    (a.abs_nonneg.trans (le_max_left _ _))

lemma point_abs (a b : KC) (h : K) :
    (ringPoint a b h).abs = a.abs * b.abs / ringRadius a b h ^ 2 := by
  rw [ringPoint, KC.abs_div, KC.abs_neg, KC.abs_mul, KC.abs_conj, KC.abs_ofK,
    abs_of_nonneg (sq_nonneg _)]

lemma point_lt (a b : KC) {h : K} (hh : h ≠ 0) : (ringPoint a b h).abs < 1 := by
  have lt := (radius_bounds a b hh).1
  have pos := (radius_nn a b).trans_lt lt
  rw [point_abs, div_lt_one (pow_pos pos _)]
  exact (prod_le a b).trans_lt ((sq_lt_sq₀ (radius_nn a b) pos.le).mpr lt)

lemma point_le (a b : KC) (h : K) : (ringPoint a b h).abs ≤ 1 := by
  by_cases hh : h = 0
  · rw [hh, point_abs]
    exact div_le_one_of_le₀ (prod_le a b) (sq_nonneg _)
  exact (point_lt a b hh).le

lemma radius_identity (a b : KC) {h : K} (hr : ringRadius a b h ≠ 0) :
    ringRadius a b h ^ 2 + (a.abs * b.abs / ringRadius a b h) ^ 2 =
      a.abs ^ 2 + b.abs ^ 2 + h ^ 2 := by
  let x := K.sqrt ((a.abs + b.abs) ^ 2 + h ^ 2)
  let y := K.sqrt ((a.abs - b.abs) ^ 2 + h ^ 2)
  have hx : x ^ 2 = _ := K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hy : y ^ 2 = _ := K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change ((x + y) / 2) ^ 2 + (a.abs * b.abs / ((x + y) / 2)) ^ 2 = _
  have e : a.abs * b.abs / ((x + y) / 2) = (x - y) / 2 := by
    change (x + y) / 2 ≠ 0 at hr
    rw [div_eq_iff hr]
    linear_combination - hx / 4 + hy / 4
  rw [e]
  linear_combination hx / 2 + hy / 2

lemma normSq_add (a b : KC) :
    (a + b).normSq = a.normSq + b.normSq + 2 * (conj a * b).re := by
  simp only [KC.normSq_apply, KC.add_re, KC.add_im, KC.mul_re, KC.conj_re, KC.conj_im]
  ring

lemma factor (a b : KC) {h : K} (hr : ringRadius a b h ≠ 0) (t : K) :
    h ^ 2 + (a + KC.phase t * b).normSq =
      ringRadius a b h ^ 2 * (1 - ringPoint a b h * KC.phase t).normSq := by
  let R := ringRadius a b h
  let w := -(ringPoint a b h * KC.phase t)
  have cross : R ^ 2 • w = conj a * (KC.phase t * b) := by
    have e : KC.ofK (R ^ 2) ≠ 0 := by simp [R, hr]
    rw [KC.smul_def]
    change _ * (-((-(conj a * b) / KC.ofK (R ^ 2)) * KC.phase t)) = _
    rw [neg_div, neg_mul, neg_neg, ← mul_assoc, mul_div_cancel₀ _ e, mul_assoc,
      mul_comm b]
  have re := congrArg KC.re cross
  rw [KC.smul_re] at re
  have wn : R ^ 2 * w.normSq = (a.abs * b.abs / R) ^ 2 := by
    have hR : R ≠ 0 := hr
    rw [← KC.sq_abs, KC.abs_neg, KC.abs_mul, KC.abs_phase, mul_one, point_abs]
    change _ * (_ / R ^ 2) ^ 2 = _
    field_simp
  rw [sub_eq_add_neg]
  change _ = R ^ 2 * (1 + w).normSq
  rw [normSq_add, normSq_add, KC.normSq_one, map_one, one_mul,
    KC.normSq_mul, KC.normSq_phase, one_mul,
    mul_add, mul_add, mul_one, wn, mul_left_comm _ (2 : K), re,
    radius_identity a b hr, KC.sq_abs, KC.sq_abs]
  abel

lemma mode_log [RenderIntegrationTheory] [IntegrationTheory] (a b : KC) {h k : K}
    (hh : 0 < h) (hk : IntK k) :
    modeZ (fun θ => KC.ofK (logRing a b h θ)) k = ringCoef a b h k := by
  have hr := (radius_nn a b).trans_lt (radius_bounds a b hh.ne').1
  have hw := point_lt a b hh.ne'
  let L := K.log (ringRadius a b h)
  have e : (fun θ => KC.ofK (logRing a b h θ)) =
      (fun _ => KC.ofK L) + (fun θ => KC.ofK (core (ringPoint a b h) θ)) := by
    funext θ
    rw [Pi.add_apply, ← KC.ofK_add, logRing, factor a b hr.ne' θ,
      K.log_mul (pow_ne_zero _ hr.ne') (core_pos hw θ), K.log_pow, core, add_div]
    rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  rw [e, modeZ_add, core_mode hw hk, ringCoef]
  split
  next he =>
    rw [he, abs_zero, mul_zero, inv_zero, neg_zero, zero_smul, add_zero,
      modeZ_at_zero, circleZ_const]
  next he => rw [modeZ_const_of_ne hk he, zero_add]

/-! ## Error on removing the regularization -/

lemma log_error {r R : K} (hr : 0 < r) (hle : r ≤ R) :
    r * |K.log R - K.log r| ≤ R - r := by
  have hp := hr.trans_le hle
  rw [abs_of_nonneg (sub_nonneg.mpr (K.log_le_log hr hle)), ← K.log_div hp.ne' hr.ne']
  have h := K.add_one_le_exp (.log (R / r))
  rw [K.exp_log (div_pos hp hr), le_div_iff₀ hr, add_mul, one_mul] at h
  rw [mul_comm]
  exact le_sub_iff_add_le.mpr h

lemma half_dist {x : K} (hn : 0 ≤ x) (hx : x ≤ 1) {w : KC} (hw : w.abs ≤ 1) :
    (x ^ 2 • w - w).abs / 2 ≤ 1 - x := by
  have e : x ^ 2 • w - w = (x ^ 2 - 1) • w := by rw [sub_smul, one_smul]
  rw [e, abs_smul, abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hn hx)),
    neg_sub, div_le_iff₀ zero_lt_two]
  calc
    _ ≤ 1 - x ^ 2 := mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_one₀ hn hx)) hw
    _ ≤ _ := by linarith only [sq_nonneg (1 - x)]

lemma higher_mode_error {r R : K} (hr : 0 < r) (hle : r ≤ R)
    {z w : KC} (hz : z.abs ≤ 1) (hw : w.abs ≤ 1)
    (eq : z = (r / R) ^ 2 • w)
    {k : K} (hk : IntK k) (hne : k ≠ 0) :
    r * ((-(2 * |k|)⁻¹) • (discMode z k - discMode w k)).abs ≤ R - r := by
  have hp := hr.trans_le hle
  have err : ((-(2 * |k|)⁻¹) • (discMode z k - discMode w k)).abs ≤ (z - w).abs / 2 := by
    have h : 0 < 2 * |k| := by positivity
    rw [abs_smul, abs_neg, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h]
    exact (mode_lip hk hz hw).trans_eq (by ring)
  refine (mul_le_mul hle err (KC.abs_nonneg _) hp.le).trans ?_
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (half_dist (div_nonneg hr.le hp.le)
    ((div_le_one hp).mpr hle) hw) hp.le).trans_eq ?_
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']

lemma error (a b : KC) (h : K) {k : K} (hk : IntK k) :
    max a.abs b.abs * (ringCoef a b h k - ringCoef a b 0 k).abs ≤ |h| := by
  by_cases hh : h = 0
  · rw [hh, sub_self, KC.abs_zero, mul_zero, abs_zero]
  rw [← radius_zero]
  rcases (radius_nn a b).eq_or_lt with he | hr
  · rw [← he, zero_mul]; exact abs_nonneg _
  obtain ⟨lt, hi⟩ := radius_bounds a b hh
  refine le_trans ?_ (sub_le_iff_le_add'.mpr hi)
  rw [ringCoef, ringCoef]
  split
  · rw [← KC.ofK_sub, KC.abs_ofK]
    exact log_error hr lt.le
  next hne =>
    rw [← smul_sub]
    refine higher_mode_error hr lt.le (point_le ..) (point_le ..) ?_ hk hne
    rw [ringPoint, ringPoint, KC.smul_def, div_pow, KC.ofK_div]
    have nz : KC.ofK (ringRadius a b 0 ^ 2) ≠ 0 :=
      mt (KC.ofK_eq_zero _).mp (pow_ne_zero _ hr.ne')
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ nz]

end Field

public theorem hasJensen [RenderIntegrationTheory] [IntegrationTheory] : Jensen where
  discMode_phase := fun hr _ hk θ => mode_polar hr hk θ
  discMode_one := mode_one
  discMode_neg := mode_neg
  discMode_lip := mode_lip
  liftsOn_discMode := mode_lifts
  ringRadius_zero := radius_zero
  ringPoint_le := point_le
  modeZ_logRing := mode_log
  ringCoef_error := error

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.JensenProof.hasJensen

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.JensenProof
