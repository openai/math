module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIPlane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APILogMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Plane cutoffs in the zoom field

* Reading the scalar formulas.
* Error bounds by the real estimates.
* Arc widths (frequency cutoff).
* Price bounds and axial expansion.

This is the scalar part of `PlaneTheory`; the cutoff-stationarity
of matrix elements is in another file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane.Scalar

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra MeasureTheory
open scoped ComplexConjugate FastAdd

variable [Zoom] [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
  [RenderIntegrationTheory] [Bessel.Theory]

-- Proving a single contract; its inputs are available throughout.

set_option linter.unusedSectionVars false

/-! ## Reading the scalar formulas -/

variable {T r s t : K} {T' r' s' t' : Hy ℝ}

private theorem turn : Reads (2*K.pi) (2*Real.pi) :=
  (Reads.ofNat 2).mul .pi_const

private theorem turn_ne : 2*K.pi ≠ 0 :=
  mul_ne_zero two_ne_zero K.pi_pos.ne'

private theorem four : (4 : K) ≠ 0 := by norm_num

private theorem Jread (hr : Reads r r') : Reads (J r) (Bessel.J r') := by
  unfold J Bessel.J
  refine Reads.div ?_ turn turn_ne
  exact reads_boxZ_k .zero turn
    (fun _ _ _ h => (hr.mul h.cos).cos)
    (.of_forall
      ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable ..))

theorem lifts_J : Lifts J := ⟨Bessel.J, fun _ _ _ h => Jread h⟩

theorem J_zero : J 0 = 1 :=
  (Jread .zeroK).eq .one (.of_forall Bessel.Theory.J_zero)

theorem abs_J (x : K) : |J x| ≤ 1 :=
  (Jread (.rep x)).abs.le .one (.of_forall (Bessel.Theory.abs_J _))

theorem taylor_J (x : K) : |J x - 1 + x^2/4| ≤ x^4 :=
  let hx := Reads.rep x
  (((Jread hx).sub .one).add ((hx.pow 2).div (.ofNat 4) four)).abs.le (hx.pow 4)
    (.of_forall (Bessel.Theory.taylor_J _))

private theorem hWave_zero_bound (x y : ℝ) : |Bessel.hWave x y| ≤ |y*x^4| := by
  rw [Bessel.hWave]
  rcases eq_or_ne y 0 with rfl|hy
  · simp
  rw [abs_div, div_le_iff₀ (abs_pos.mpr (pow_ne_zero _ hy)), ← abs_mul]
  exact (Bessel.Theory.taylor_J _).trans
    ((le_abs_self _).trans (by rw [show (y*x)^4 = y*x^4*y^3 by ring]))

private theorem hWave_read (hr : Reads r r') (ht : Reads t t') :
    Reads (hWave r t) (Bessel.hWave r' t') := by
  rcases eq_or_ne t 0 with rfl|hn
  · rw [hWave, zero_pow (by decide : 3 ≠ 0), div_zero]
    refine reads_zero_iff.mpr (((ht.mul (hr.pow 4)).flat_iff.mpr (zero_mul _)).of_bound ?_)
    exact .of_abs_le (.of_forall (hWave_zero_bound _ _))
  have htr := ht.mul hr
  exact (((Jread htr).sub .one).add ((htr.pow 2).div (.ofNat 4) four)).div (ht.pow 3)
    (pow_ne_zero _ hn)

theorem lifts_hWave : Lifts (Function.uncurry hWave) :=
  ⟨Function.uncurry Bessel.hWave, fun _ _ _ h => hWave_read h.fst h.snd⟩

private theorem alg {F : Type} [Field F] [CharZero F] (x y z : F) :
    (z-1)/y = y^2 * ((z - 1 + (y*x)^2/4) / y^3) - y*x^2/4 := by
  rcases eq_or_ne y 0 with rfl|hn
  · simp
  · field_simp
    ring

private theorem lWave_read (hr : Reads r r') (ht : Reads t t') :
    Reads (lWave r t) (Bessel.lWave r' t') := by
  rw [lWave, alg r, ← hWave]
  exact (((ht.pow 2).mul (hWave_read hr ht)).sub
      ((ht.mul (hr.pow 2)).div (.ofNat 4) four)).congr
    (.of_forall (alg ..).symm)

theorem lifts_lWave : Lifts (Function.uncurry lWave) :=
  ⟨Function.uncurry Bessel.lWave, fun _ _ _ h => lWave_read h.fst h.snd⟩

private theorem bessel_wave (x y z : ℝ) :
    4 * Bessel.J (z*x) * Bessel.hWave y z + 4 * Bessel.J (z*y) * Bessel.hWave x z
      = Bessel.fWave x y z := by
  unfold Bessel.hWave Bessel.fWave
  rcases eq_or_ne z 0 with rfl|hn
  · simp
  · field_simp
    ring

private theorem fWave_read (hr : Reads r r') (hs : Reads s s') (ht : Reads t t') :
    Reads (fWave r s t) (Bessel.fWave r' s' t') := by
  rw [fWave_eq]
  exact ((((Reads.ofNat 4).mul (Jread (ht.mul hr))).mul (hWave_read hs ht)).add
    (((Reads.ofNat 4).mul (Jread (ht.mul hs))).mul (hWave_read hr ht))).congr
      (.of_forall (bessel_wave ..))

theorem lifts_fWave : Lifts (fun x : K × K × K => fWave x.1 x.2.1 x.2.2) :=
  ⟨fun x => Bessel.fWave x.1 x.2.1 x.2.2, fun _ _ _ h => fWave_read h.fst h.snd.fst h.snd.snd⟩

private theorem euler_read : Reads eulerJ Bessel.eulerJ := .real _

private theorem h_read (hr : Reads r r') : Reads (h r) (Bessel.h r') := by
  rw [show h r = (r * r.rlog - r^2 * (eulerJ + 1)) / 4 by rw [h, K.rlog]; ring]
  exact (((hr.mul hr.rlog).sub ((hr.pow 2).mul (euler_read.add .one))).div
    (.ofNat 4) four).congr (.of_forall (by intro; rw [Bessel.h]; ring))

theorem lifts_h : Lifts h := ⟨Bessel.h, fun _ _ _ v => h_read v⟩

theorem reads_fCut (hT : Reads T T') (hr : Reads r r') (hs : Reads s s') :
    Reads (fCut T r s) (Bessel.fCut T' r' s') := by
  unfold fCut Bessel.fCut
  exact reads_boxZ_k .zero hT (fun _ _ _ ht => fWave_read hr hs ht)
    (.of_forall ((Bessel.Theory.continuous_fWave ..).intervalIntegrable ..))

theorem lifts_fCut : Lifts (fun x : K × K × K => fCut x.1 x.2.1 x.2.2) :=
  ⟨fun x => Bessel.fCut x.1 x.2.1 x.2.2, fun _ _ _ h => reads_fCut h.fst h.snd.fst h.snd.snd⟩

private theorem lCut_read (hT : Reads T T') (hr : Reads r r') (hT0 : T ≠ 0) :
    Reads (lCut T r) (Bessel.lCut T' r') := by
  unfold lCut Bessel.lCut
  refine Reads.add ?_ (hT.log hT0)
  exact reads_boxZ_k .zero hT (fun _ _ _ ht => lWave_read hr ht)
    (.of_forall ((Bessel.Theory.continuous_lWave.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable ..))

theorem liftsOn_lCut : LiftsOn (Function.uncurry lCut) {x | 0 < x.1} :=
  ⟨Function.uncurry Bessel.lCut,
    fun _ hx _ h => lCut_read h.fst h.snd (ne_of_gt hx)⟩

private theorem hCut_read (hT : Reads T T') (hr : Reads r r') (hT0 : T ≠ 0) :
    Reads (hCut T r) (Bessel.hCut T' r') := by
  unfold hCut Bessel.hCut
  refine Reads.sub ?_ (((hr.pow 2).div (.ofNat 4) four).mul (hT.log hT0))
  exact reads_boxZ_k .zero hT (fun _ _ _ ht => hWave_read hr ht)
    (.of_forall ((Bessel.Theory.continuous_hWave.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable ..))

theorem liftsOn_hCut : LiftsOn (Function.uncurry hCut) {x | 0 < x.1} :=
  ⟨Function.uncurry Bessel.hCut,
    fun _ hx _ h => hCut_read h.fst h.snd (ne_of_gt hx)⟩

private theorem J_circle (a b : K) :
    (J (K.sqrt (a^2+b^2)) : KC) =
      ∫ᶻ φ, KC.phase (a*K.cos φ + b*K.sin φ) ∂circleZ := by
  have ha := Reads.rep a
  have hb := Reads.rep b
  rw [circleZ_eq_boxZ]
  have h : Reads (∫ᶻ φ in 0..2*K.pi, KC.phase (a*K.cos φ + b*K.sin φ))
      (∫ φ in 0..2*Real.pi, Complex.exp (Complex.ofReal
        (rep a * Real.cos φ + rep b * Real.sin φ) * Complex.I)) :=
    reads_boxZ_k .zero turn (fun _ _ _ v => ((ha.mul v.cos).add (hb.mul v.sin)).phase)
      (.of_forall (by intro; apply Continuous.intervalIntegrable; fun_prop))
  refine (Jread (((ha.pow 2).add (hb.pow 2)).sqrt)).ofK.eq
    ((turn.inv turn_ne).smul h) (.of_forall ?_)
  intro
  rw [Bessel.Theory.J_eq_exp, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, ← div_eq_inv_mul]

theorem J_eq_exp (t : K) (x : KC) :
    (J (t*x.abs) : KC) =
      ∫ᶻ φ, KC.phase (t * (conj (KC.phase φ) * x).re) ∂circleZ := by
  have lhs : J (t*x.abs) = J (t • x).abs := by
    rw [KC.smul_def, KC.abs_mul, KC.abs_ofK]
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, J_neg]
  rw [lhs, KC.abs, KC.normSq_apply, J_circle]
  refine integralZ_congr fun φ _ => congrArg KC.phase ?_
  rw [KC.smul_re, KC.smul_im, KC.mul_re, KC.conj_re, KC.conj_im, KC.phase_re, KC.phase_im]
  ring

/-! ## Pointwise errors -/

private theorem reads_q (hT : Reads T T') (hr : Reads r r') (h : 0 < T*r) :
    Reads (20 / K.sqrt (T*r)) (20 / Real.sqrt (T'*r')) :=
  (Reads.ofNat 20).div (hT.mul hr).sqrt (K.sqrt_pos.mpr h).ne'

theorem lCut_error (hT : 0 < T) (hr : 0 < r) :
    |lCut T r - l r| ≤ 20 / K.sqrt (T*r) :=
  let a := Reads.rep T
  let b := Reads.rep r
  ((lCut_read a b hT.ne').sub (euler_read.sub (b.log hr.ne'))).abs.le
    (reads_q a b (mul_pos hT hr))
    (((a.ev_pos hT).and (b.ev_pos hr)).mono fun h => Bessel.Theory.lCut_error h.1 h.2)

private theorem hCut_abs (T r : K) : hCut T |r| = hCut T r := by
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr]
  rw [abs_of_nonpos hr, hCut, hCut, neg_sq]
  refine congrArg (· - _) (integralZ_congr fun _ _ => ?_)
  rw [hWave, hWave, mul_neg, neg_sq, J_neg]

theorem hCut_error (hT : 0 < T) (r : K) :
    |hCut T r - h r| ≤ 1 / T^2 := by
  rw [← hCut_abs, ← show h |r| = h r by rw [h, h, sq_abs, K.log_abs]]
  have a := Reads.rep T
  have b := (Reads.rep r).abs
  exact ((hCut_read a b hT.ne').sub (h_read b)).abs.le
    (Reads.oneK.div (a.pow 2) (pow_ne_zero _ hT.ne'))
    ((a.ev_pos hT).mono fun h => Bessel.Theory.hCut_error h (abs_nonneg _))

-- To use the Bessel splitting, average the hCut error.

open Real in
private theorem mean_h_error {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    |(∫ θ in 0..2*π, Bessel.hCut c (Bessel.rayLen x y θ)) / (2*π)
     - (∫ θ in 0..2*π, Bessel.h (Bessel.rayLen x y θ)) / (2*π)| ≤ 1/c^2 := by
  have pos : 0 < 2*π := by positivity
  have hl : Continuous (Bessel.rayLen x y) := by unfold Bessel.rayLen; fun_prop
  rw [← sub_div, ← intervalIntegral.integral_sub, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  · simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos pos] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := 2*π) (C := 1/c^2)
        (f := fun θ => Bessel.hCut c (Bessel.rayLen x y θ) - Bessel.h (Bessel.rayLen x y θ))
        (fun _ _ => Bessel.Theory.hCut_error hc (sqrt_nonneg _)))
  · exact ((Bessel.Theory.continuous_hCut c).comp hl).intervalIntegrable ..
  · exact (Bessel.Theory.continuous_h.comp hl).intervalIntegrable ..

private theorem diff_add {x y u v a b : ℝ} (hx : |x-y| ≤ a) (hu : |u-v| ≤ b) :
    |x+u - (y+v)| ≤ a+b := by
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add hx hu)

private theorem diff_sub {x y u v a b : ℝ} (hx : |x-y| ≤ a) (hu : |u-v| ≤ b) :
    |x-u - (y-v)| ≤ a+b := by
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add hx hu)

private theorem diff_mul {x y c a : ℝ} (hc : 0 ≤ c) (hx : |x-y| ≤ a) :
    |c*x - c*y| ≤ c*a := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hx hc

private theorem bessel_error {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    |Bessel.fCut c x y - Bessel.f x y| ≤
      y^2 * (20 / Real.sqrt (c*x)) + x^2 * (20 / Real.sqrt (c*y)) + 16 / c^2 := by
  rw [Bessel.Theory.fCut_split, Bessel.Theory.f_split hx hy,
    show 16 / c^2 = 4 * (1/c^2 + 1/c^2 + 2*(1/c^2)) by ring]
  exact diff_sub (diff_add (diff_mul (sq_nonneg _) (Bessel.Theory.lCut_error hc hx))
    (diff_mul (sq_nonneg _) (Bessel.Theory.lCut_error hc hy)))
    (diff_mul (by norm_num) (diff_sub
      (diff_add (Bessel.Theory.hCut_error hc hx.le) (Bessel.Theory.hCut_error hc hy.le))
      (diff_mul (by norm_num) (mean_h_error hc x y))))

theorem fCut_error (hT : 0 < T) (hr : 0 < r) (hs : 0 < s) :
    |fCut T r s - f r s| ≤
      s^2 * (20 / K.sqrt (T*r)) + r^2 * (20 / K.sqrt (T*s)) + 16 / T^2 := by
  have a := Reads.rep T
  have b := Reads.rep r
  have c := Reads.rep s
  have d : Reads (f r s) (Bessel.f (rep r) (rep s)) :=
    (((b.pow 2).add (c.pow 2)).mul ((b.log hr.ne').sub (c.log hs.ne')).abs).sub
      ((b.pow 2).sub (c.pow 2)).abs
  exact ((reads_fCut a b c).sub d).abs.le
    ((((c.pow 2).mul (reads_q a b (mul_pos hT hr))).add
        ((b.pow 2).mul (reads_q a c (mul_pos hT hs)))).add
      ((Reads.ofNat 16).div (a.pow 2) (pow_ne_zero _ hT.ne')))
    (((a.ev_pos hT).and ((b.ev_pos hr).and (c.ev_pos hs))).mono fun h =>
      bessel_error h.1 h.2.1 h.2.2)

/-! ## Scaling and increments -/

theorem lifts_lWave' (r : K) : Lifts (lWave r) :=
  ((LiftsOn.const r).pair .id).post lifts_lWave

theorem lifts_hWave' (r : K) : Lifts (hWave r) :=
  ((LiftsOn.const r).pair .id).post lifts_hWave

theorem lifts_fWave' (r s : K) : Lifts (fWave r s) :=
  ((LiftsOn.const r).pair ((LiftsOn.const s).pair .id)).post lifts_fWave

private theorem scale {g : K → K} (hg : Lifts g) (c T : K) :
    integralZ (boxZ 0 (c*T)) g = ∫ᶻ u in 0..T, c * g (c*u) := by
  have dim : Nat.card (Cart.Index K) = 1 := (Nat.card_unique (α := Unit))
  rw [integralZ_const_mul]
  simpa only [dim, pow_one, smul_eq_mul, mul_zero] using
    (boxZ_scale (c := c) (a := 0) (b := T) (hg.restrict _)).symm

theorem lCut_mul {c : K} (hT : 0 < T) (hc : 0 < c) (r : K) :
    lCut T (c*r) = lCut (c*T) r - K.log c := by
  rw [lCut, lCut, K.log_mul hc.ne' hT.ne', scale (lifts_lWave' r),
    add_sub_assoc, add_sub_cancel_left]
  refine congrArg (· + _) (integralZ_congr fun t _ => ?_)
  rw [lWave, lWave, ← mul_assoc, mul_comm t c, div_mul_eq_div_div_swap,
    mul_div_cancel₀ _ hc.ne']

private theorem hWave_mul {c : K} (hc : 0 < c) (r t : K) :
    hWave (c*r) t = c^2 * (c * hWave r (c*t)) := by
  rw [hWave, hWave, ← mul_assoc t, mul_comm t c, mul_pow c, ← mul_assoc (c^2),
    ← pow_succ, div_mul_eq_div_div_swap, mul_div_cancel₀ _ (pow_ne_zero _ hc.ne')]

theorem hCut_mul {c : K} (hT : 0 < T) (hc : 0 < c) (r : K) :
    hCut T (c*r) = c^2 * (hCut (c*T) r + r^2/4 * K.log c) := by
  rw [hCut, hCut, K.log_mul hc.ne' hT.ne', scale (lifts_hWave' r),
    show hWave (c*r) = _ from funext (hWave_mul hc r), integralZ_const_mul]
  ring

theorem fCut_mul (T : K) {c : K} (hc : 0 < c) (r s : K) :
    fCut T (c*r) (c*s) = c^2 * fCut (c*T) r s := by
  rw [fCut, fCut, scale (lifts_fWave' r s), ← integralZ_const_mul]
  refine integralZ_congr fun t _ => ?_
  rw [fWave_eq, fWave_eq, hWave_mul hc, hWave_mul hc, ← mul_assoc t, ← mul_assoc t, mul_comm t c]
  ring

theorem wave_diff {g : K → K} (hg : Lifts g) (T U : K) :
    integralZ (boxZ 0 U) g - integralZ (boxZ 0 T) g = integralZ (boxZ T U) g :=
  sub_eq_iff_eq_add'.mpr (boxZ_add_k (hg.restrict _)).symm

variable {U : K}

private theorem interval_ne (hT : 0 < T) (hU : 0 < U) :
    ∀ t ∈ Set.uIcc T U, t ≠ 0 :=
  fun _ ht => ((lt_min hT hU).trans_le ht.1).ne'

private theorem log_diff (hT : 0 < T) (hU : 0 < U) :
    K.log U - K.log T = ∫ᶻ t in T..U, 1 / t := by
  have ne := interval_ne hT hU
  symm
  exact integralZ_eq_sub (.log .id ne) (.div (.const _) .id ne)
    (fun t ht => (HasDifZ.id (x := t) (v := 1)).log (ne t (Set.uIoo_subset_uIcc_self ht)))

theorem logCut_diff (hT : 0 < T) (hU : 0 < U) (r : K) :
    logCut T r - logCut U r = ∫ᶻ t in T..U, J (t*r) / t := by
  rw [logCut, logCut, sub_sub_sub_cancel_left, lCut, lCut, add_sub_add_comm,
    wave_diff (lifts_lWave' _), log_diff hT hU, ← integralZ_add]
  exact integralZ_congr fun _ _ => by rw [lWave, sub_div, sub_add_cancel]

private theorem correction_diff (hT : 0 < T) (hU : 0 < U) :
    1/(2*U^2) - 1/(2*T^2) = ∫ᶻ t in T..U, (-1) / t^3 := by
  have ne := interval_ne hT hU
  have nz (t) (ht : t ∈ Set.uIcc T U) : 2*t^2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (ne t ht))
  symm
  refine integralZ_eq_sub (f := fun t => 1/(2*t^2))
    (.div (.const _) (.mul (.const _) (.pow .id 2)) nz)
    (.div (.const _) (.pow .id _) (fun t ht => pow_ne_zero _ (ne t ht))) ?_
  intro t ht
  have ht' := Set.uIoo_subset_uIcc_self ht
  convert! (HasDifZ.const (1 : K)).div
    ((HasDifZ.const (2 : K)).mul ((HasDifZ.id (x := t) (v := 1)).pow 2)) (nz t ht') using 1
  have := ne t ht'
  norm_num
  field_simp

theorem hSharp_diff (hT : 0 < T) (hU : 0 < U) (r : K) :
    hSharp U r - hSharp T r = ∫ᶻ t in T..U, J (t*r) / t^3 := by
  rw [hSharp, hSharp, sub_sub_sub_comm, hCut, hCut, sub_sub_sub_comm _ (_ * _),
    correction_diff hT hU, wave_diff (lifts_hWave' _), ← mul_sub, log_diff hT hU,
    ← integralZ_const_mul, ← integralZ_sub, ← integralZ_sub]
  refine integralZ_congr fun t ht => ?_
  rw [boxZ_set_k] at ht
  have := interval_ne hT hU t ht
  rw [hWave]
  field_simp
  ring

/-! ## Arc widths -/

variable {p q : ℝ} {x y : K → KC}

theorem arc_J (hx : Arc x) (hp : ∀ t ∈ delta, Price p (x t - x 0))
    (hT : Price (-p) T) :
    Arc (fun t => J (T * (x t).abs)) := by
  suffices H : Arc (fun t => (J (T * (x t).abs) : KC)) by
    simpa only [KC.ofK_re] using H.re
  simp only [J_eq_exp]
  refine arc_integralZ_finite (fun φ _ => ?_) (fun t _ => ?_)
  · refine Arc.phase (.mul (.const _) (.re (.mul (.const _) hx))) ?_
    intro t ht
    rw [← mul_sub, ← KC.sub_re, ← mul_sub]
    simpa only [zero_add, neg_add_cancel] using hT.mul (((Price.phase φ).conj.mul (hp t ht)).re)
  · exact .phase (.mul (.const _) (.re (.mul (.conj (.phase .id)) (.const _))))

private theorem price_freq (hT : Price p T) (ht : t ∈ (boxZ 0 T).set) : Price p t := by
  apply hT.of_abs_le
  rw [boxZ_set_k, Set.mem_uIcc] at ht
  rcases ht with ⟨ha, hb⟩|⟨ha, hb⟩
  · rw [abs_of_nonneg ha]
    exact hb.trans (le_abs_self _)
  · rw [abs_of_nonpos hb]
    exact (neg_le_neg ha).trans (neg_le_abs _)

theorem arc_lCut (hx : Arc x) (hp : ∀ t ∈ delta, Price p (x t - x 0))
    (hT : Price (-p) T) :
    Arc (fun t => lCut T (x t).abs) := by
  refine Arc.add (arc_integralZ_finite (f := fun t => lWave (x t).abs) ?_
    (fun t _ => (lifts_lWave' _).restrict _)) (.const _)
  intro u hu
  unfold lWave
  simp only [div_eq_mul_inv]
  exact ((arc_J hx hp (price_freq hT hu)).sub (.const _)).mul (.const _)

private theorem arc_abs_sq (hx : Arc x) : Arc (fun t => (x t).abs^2) := by
  simp only [KC.sq_abs, KC.normSq_apply]
  exact .add (hx.re.pow _) (hx.im.pow _)

private theorem arc_hWave (hx : Arc x) (hp : ∀ t ∈ delta, Price p (x t - x 0))
    (hT : Price (-p) T) :
    Arc (fun t => hWave (x t).abs T) := by
  simp only [hWave, mul_pow, div_eq_mul_inv]
  exact .mul (.add ((arc_J hx hp hT).sub (.const _))
    (.mul (.mul (.const _) (arc_abs_sq hx)) (.const _))) (.const _)

theorem arc_hCut (hx : Arc x) (hp : ∀ t ∈ delta, Price p (x t - x 0))
    (hT : Price (-p) T) :
    Arc (fun t => hCut T (x t).abs) := by
  simp only [hCut, div_eq_mul_inv]
  exact .sub (arc_integralZ_finite
    (fun _ hu => arc_hWave hx hp (price_freq hT hu))
    (fun _ _ => (lifts_hWave' _).restrict _))
    (.mul (.mul (arc_abs_sq hx) (.const _)) (.const _))

theorem arc_fCut (hx : Arc x) (hy : Arc y)
    (hp : ∀ t ∈ delta, Price p (x t - x 0)) (hq : ∀ t ∈ delta, Price p (y t - y 0))
    (hT : Price (-p) T) :
    Arc (fun t => fCut T (x t).abs (y t).abs) := by
  unfold fCut
  refine arc_integralZ_finite ?_ (fun _ _ => (lifts_fWave' ..).restrict _)
  intro u hu
  have h := price_freq hT hu
  simp only [fWave_eq]
  exact .add (.mul (.mul (.const _) (arc_J hx hp h)) (arc_hWave hy hq h))
    (.mul (.mul (.const _) (arc_J hy hq h)) (arc_hWave hx hp h))

/-! ## Second derivative of J -/

private theorem J_cos (r : K) : J r = ∫ᶻ φ, K.cos (r * K.cos φ) ∂circleZ := by
  rw [J, circleZ_eq_boxZ, smul_eq_mul, div_eq_inv_mul]

private theorem circle_cos_sq :
    ∫ᶻ φ, K.cos φ ^ 2 ∂circleZ = (1 : K) / 2 := by
  have e : ∫ᶻ φ, K.cos φ ^ 2 ∂circleZ = ∫ᶻ φ, K.sin φ ^ 2 ∂circleZ := by
    rw [← circleZ_translate (K.pi/2) (PeriodicAngle.cos.post (·^2))
      (.pow (.cos .id) 2)]
    refine integralZ_congr fun φ _ => ?_
    rw [K.cos_add, K.sin_pi_div_two, K.cos_pi_div_two, mul_zero, mul_one, zero_sub, neg_sq]
  rw [eq_div_iff two_ne_zero, mul_two]
  nth_rw 1 [e]
  simp only [← integralZ_add, K.sin_sq_add_cos_sq, circleZ_const]

theorem iterZ_two_J (r : K) :
    iterZ 2 (fun t => J (t*r)) 0 1 = -(r^2) / 2 := by
  let c (φ) := r * K.cos φ
  let f t φ := K.cos (t*c φ)
  let g t φ := -K.sin (t*c φ) * c φ
  let k t φ := -(K.cos (t*c φ) * c φ) * c φ
  have hc (t φ : K) : HasDifZ (fun u => u*c φ) t 1 (c φ) := by
    simpa only [one_mul, mul_zero, add_zero] using
      (HasDifZ.id (x := t) (v := 1)).mul (.const (c φ))
  let S : Set (K × K) := Set.univ ×ˢ circleZ.set
  have lc : LiftsOn (fun x : K × K => c x.2) S :=
    .mul (.const _) (.cos (.snd .id))
  have la := (LiftsOn.fst .id).mul lc
  have lf : LiftsOn (Function.uncurry f) S := la.cos
  have lg : LiftsOn (Function.uncurry g) S := la.sin.neg.mul lc
  have lk : LiftsOn (Function.uncurry k) S := (la.cos.mul lc).neg.mul lc
  have d (t) : difZ (fun u => J (u*r)) t 1 = integralZ circleZ (g t) := by
    simp only [J_cos, mul_assoc]
    exact (hasDifZ_integralZ .univ lf lg (fun _ _ _ _ => (hc _ _).cos)).difZ
  rw [iterZ_succ]
  simp only [iterZ_succ, iterZ_zero, Pi.one_apply, d]
  refine (hasDifZ_integralZ .univ lg lk (fun t _ φ _ => ?_)).difZ.trans ?_
  · simpa only [mul_zero, add_zero] using (hc t φ).sin.neg.mul (.const (c φ))
  · rw [div_eq_mul_one_div, ← circle_cos_sq, ← integralZ_const_mul]
    refine integralZ_congr fun φ _ => ?_
    simp only [k, c, zero_mul, K.cos_zero]
    ring

/-! ## Price bounds and axial expansion

To estimate integrals from 0 with density priced after multiplying by `t`,
use the logarithmic-measure lemma. This works thanks to the liftability
even at 0.
-/

private theorem mul0 (hr : Price p r) (hs : Price 0 s) :
    Price p (r*s) :=
  (add_zero p) ▸ hr.mul hs

private theorem mul0' (hr : Price 0 r) (hs : Price p s) :
    Price p (r*s) :=
  (zero_add p) ▸ hr.mul hs

private theorem half_sin (hr : Price p r) : Price p (K.sin (r/2)) := by
  have h : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  simpa only [sub_zero, K.sin_zero] using ((hr.div h).sub .zero).sin_sub

private theorem div4 (hr : Price p r) : Price p (r/4) :=
  (sub_zero p) ▸ hr.div (ExactPrice.one.low.of_abs_le (by norm_num))

private theorem sq_price (hr : Price p r) : Price (2*p) (r^2) := by
  rw [sq, two_mul]; exact hr.mul hr

private theorem cos_diff (ha : Price p (r+s)) (hd : Price q (r-s)) :
    Price (p+q) (K.cos r - K.cos s) := by
  let a := (r+s)/2
  let d := (r-s)/2
  have hr : r = a + d := by unfold a d; ring
  have hs : s = a + -d := by unfold a d; ring
  rw [hr, hs, K.cos_add, K.cos_add, K.cos_neg, K.sin_neg, sub_sub_sub_cancel_left]
  exact ((half_sin ha).mul (half_sin hd).neg).sub ((half_sin ha).mul (half_sin hd))

private theorem J_diff (ha : Price p (r+s)) (hd : Price q (r-s)) :
    Price (p+q) (J r - J s) := by
  rw [J_cos, J_cos, ← integralZ_sub]
  refine price_circleZ (.sub (.cos (.mul (.const _) (.cos .id)))
    (.cos (.mul (.const _) (.cos .id)))) ?_
  intro φ _
  refine cos_diff ?_ ?_
  · rw [← add_mul]; exact mul0 ha (.cos _)
  · rw [← sub_mul]; exact mul0 hd (.cos _)

private theorem J_price (r : K) : Price 0 (J r) :=
  Price.one.of_abs_le ((abs_J r).trans (le_abs_self _))

private theorem J_div_diff (ha : Price p (r+s)) (hd : Price q (r-s)) (t : K) :
    Price (p+q) ((J (t*r) - J (t*s))/t^2) := by
  rcases eq_or_ne t 0 with rfl|ht
  · rw [zero_pow (by decide : 2 ≠ 0), div_zero]
    exact .zero
  obtain ⟨d, h⟩ := exists_exact ht
  rw [show p+q = d+p + (d+q) - (d+d) by ring, sq]
  refine Price.div (J_diff ?_ ?_) (h.low.mul h.low)
  · rw [← mul_add]; exact h.price.mul ha
  · rw [← mul_sub]; exact h.price.mul hd

private theorem J_div (hr : Price p r) (t : K) :
    Price (2*p) ((J (t*r) - 1)/t^2) := by
  rw [two_mul]
  simpa only [mul_zero, J_zero] using J_div_diff (hr.add .zero) (hr.sub .zero) t

theorem price_lCut (hT : 0 < T) (r : K) : Price 0 (lCut T r) := by
  refine Price.add (price_logMeasure le_rfl hT.le ((lifts_lWave' r).restrict _) ?_) (.log _)
  intro u _
  rcases eq_or_ne u 0 with rfl|hu
  · rw [zero_smul]; exact .zero
  rw [smul_eq_mul, lWave, mul_div_cancel₀ _ hu]
  exact (J_price _).sub .one

private theorem wave_alg (ht : t ≠ 0) (r : K) :
    t * hWave r t = (J (t*r) - 1)/t^2 + r^2/4 := by
  rw [hWave]; field_simp

private theorem wave_price (hr : Price p r) (t : K) :
    Price (2*p) (t * hWave r t) := by
  rcases eq_or_ne t 0 with rfl|ht
  · rw [zero_mul]; exact .zero
  rw [wave_alg ht]
  exact (J_div hr t).add (div4 (sq_price hr))

theorem price_hCut (hT : 0 < T) (hr : Price p r) :
    Price (2*p) (hCut T r) :=
  Price.sub (price_logMeasure le_rfl hT.le ((lifts_hWave' r).restrict _)
      (fun u _ => wave_price hr u))
    (mul0 (div4 (sq_price hr)) (.log _))

theorem price_hCut_sub (hT : 0 < T) (hr : Price p r) (hs : Price p s)
    (hd : Price q (r - s)) :
    Price (p+q) (hCut T r - hCut T s) := by
  have w : Price (p+q) (r^2/4 - s^2/4) := by
    rw [← sub_div, sq_sub_sq]
    exact div4 ((hr.add hs).mul hd)
  rw [hCut, hCut, sub_sub_sub_comm, ← integralZ_sub, ← sub_mul]
  refine Price.sub (price_logMeasure le_rfl hT.le
    (((lifts_hWave' r).restrict _).sub ((lifts_hWave' s).restrict _)) ?_)
    (mul0 w (.log _))
  intro t _
  rcases eq_or_ne t 0 with rfl|ht
  · rw [zero_smul]; exact .zero
  rw [smul_eq_mul, mul_sub, wave_alg ht, wave_alg ht,
    add_sub_add_comm, ← sub_div, sub_sub_sub_cancel_right]
  exact (J_div_diff (hr.add hs) hd t).add w

private theorem axial_alg (ht : t ≠ 0) (r s : K) :
    t * (fWave r s t - s^2 * lWave r t - 4 * hWave s t) =
      (J (t*r) - 1)/t^2 * (4 * (J (t*s)-1))
      + 4 * J (t*s) * (t * hWave r t) := by
  rw [fWave_eq, lWave, hWave]
  field_simp
  ring

theorem price_fCut_axial (hT : 0 < T) (hr : Price p r) (s : K) :
    Price (2*p) (fCut T r s - s^2 * lCut T r - 4 * hCut T s) := by
  suffices Price (2*p) (∫ᶻ t in 0..T, fWave r s t - s^2 * lWave r t - 4 * hWave s t) by
    rw [integralZ_sub, integralZ_sub, integralZ_const_mul, integralZ_const_mul] at this
    rw [fCut, lCut, hCut]
    convert! this using 1
    ring
  refine price_logMeasure le_rfl hT.le
    (.sub (.sub ((lifts_fWave' r s).restrict _)
        (.mul (.const _) ((lifts_lWave' _).restrict _)))
      (.mul (.const _) ((lifts_hWave' _).restrict _))) ?_
  intro t _
  rcases eq_or_ne t 0 with rfl|ht
  · rw [zero_smul]; exact .zero
  rw [smul_eq_mul, axial_alg ht]
  exact (mul0 (J_div hr t) (mul0 (.ofNat 4) ((J_price _).sub .one))).add
    (mul0' (mul0 (.ofNat 4) (J_price _)) (wave_price hr t))

theorem price_fCut (hT : 0 < T) (hr : Price p r) (hs : Price p s) :
    Price (2*p) (fCut T r s) := by
  have w := ((price_fCut_axial hT hr s).add (mul0' (.ofNat 4) (price_hCut hT hs))).add
    (mul0 (sq_price hs) (price_lCut hT r))
  simpa only [sub_add_cancel] using w

private theorem lCut_abs (T r : K) : lCut T |r| = lCut T r := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, lCut, lCut]
  refine congrArg (· + _) (integralZ_congr fun _ _ => ?_)
  rw [lWave, lWave, mul_neg, J_neg]

private theorem lCut_gain (hT : 0 < T) (hl : Low q T) (hr : Price p r) :
    Price ((3*p-q)/2) (r^2 * (lCut T r - l r)) := by
  rcases eq_or_ne r 0 with rfl|hn
  · rw [sq, zero_mul, zero_mul]; exact .zero
  obtain ⟨d, hd⟩ := exists_exact hn
  have hb := lCut_error hT (abs_pos.mpr hn)
  rw [lCut_abs, show l |r| = l r by rw [l, l, K.log_abs]] at hb
  have hs := (hl.mul hd.abs.low).sqrt (mul_nonneg hT.le (abs_nonneg _))
  have pl := ((Price.ofNat 20).div hs).of_abs_le (hb.trans (le_abs_self _))
  refine ((sq_price hd.price).mul pl).mono ?_
  linarith only [hr.le hd.low]

theorem price_hCut_error {q : ℝ} (hT : 0 < T) (hl : Low q T) (r : K) :
    Price (-2*q) (hCut T r - h r) := by
  have h2 : Low (2*q) (T^2) := by rw [two_mul, sq]; exact hl.mul hl
  rw [neg_mul, ← zero_sub (2*q)]
  exact (Price.one.div h2).of_abs_le ((hCut_error hT r).trans (le_abs_self _))

theorem price_lCut_hCut (hT : 0 < T) (hl : Low q T) (hr : Price p r) :
    Price (min ((3*p-q)/2) (-2*q)) (r^2 * (lCut T r + 1) + 4 * hCut T r) := by
  have hc := mul0' (.ofNat 4) (price_hCut_error hT hl r)
  rw [show r^2 * (lCut T r + 1) + 4 * hCut T r =
      r^2 * (lCut T r - l r) + 4 * (hCut T r - h r) by rw [l, h]; ring]
  exact ((lCut_gain hT hl hr).mono (min_le_left _ _)).add (hc.mono (min_le_right _ _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane.Scalar
