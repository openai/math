module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeDecoderScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Stamp estimates

For the scalar references of the decoder. See Cp4–5, Vi.
Also a leading-order estimate for the average exit on pure
four-periodic bits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Stamps

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.UPar
open Ultra Ultra.Budget Param CPU CPU.Spec MeasureTheory

/-! ## Pointwise -/

section
open Real (sin cos pi)

private theorem mul_unit_diff {x y x' y' : ℝ} (hx : |x| ≤ 1) (hy : |y'| ≤ 1) :
    |x*y - x'*y'| ≤ |x-x'| + |y-y'| := by
  rw [show x*y - x'*y' = (x-x')*y' + x*(y-y') by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy)
    (mul_le_of_le_one_left (abs_nonneg _) hx)

theorem pow_unit_diff (n : ℕ) {x x' : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) :
    |x^n - x'^n| ≤ n * |x-x'| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_one_mul]
    exact (mul_unit_diff ((abs_pow ..).trans_le (pow_le_one₀ (abs_nonneg _) hx)) hx').trans
      (add_le_add ih le_rfl)

private theorem cos_diff (t t' : ℝ) :
    |cos (pi*t/2) - cos (pi*t'/2)| ≤ 5 * |t-t'| := by
  refine (Real.abs_cos_sub_cos_le ..).trans ?_
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  refine (div_le_self (by positivity) (by norm_num)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (abs_nonneg _)

private theorem sin_diff (u u' : ℝ) :
    |sin (pi*u) - sin (pi*u')| ≤ 5 * |u-u'| := by
  refine (Real.abs_sin_sub_sin_le ..).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (abs_nonneg _)

theorem stampLip (m : ℕ) (t t' u u' : ℝ) :
    |stamp m t u - stamp m t' u'| ≤ 10 * m * (|t - t'| + |u - u'|) := by
  have bd (x y) : |cos x * sin y| ≤ 1 :=
    (abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (Real.abs_sin_le_one _))
  unfold stamp
  refine (pow_unit_diff _ (bd ..) (bd ..)).trans ?_
  push_cast
  rw [show (10:ℝ) * m = 2 * m * 5 by ring, mul_assoc (2 * _), mul_add 5]
  exact mul_le_mul_of_nonneg_left
    ((mul_unit_diff (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)).trans
      (add_le_add (cos_diff ..) (sin_diff ..))) (by positivity)

variable [UIdx]

theorem stampAtLip (y m : ℕ) (q q' : ℝ) :
    |stampAt y m q - stampAt y m q'| ≤ 20 * m * (|q - q'| / grid.width y) := by
  refine (stampLip ..).trans ?_
  rw [show (20:ℝ) * m = 10 * m * 2 by ring, mul_assoc (10 * _), two_mul]
  simp only [Grid.wide, Grid.fine, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos (grid.radius_pos _), abs_of_pos (grid.width_pos _)]
  have hp := grid.width_pos y
  gcongr
  rw [grid.radius_eq]
  exact le_mul_of_one_le_left hp.le (by exact_mod_cast grid.half_pos y)

theorem stampAt_point (y m : ℕ) (hm : 0 < m) (i : ℤ) :
    stampAt y m (grid.point y i) = 0 := by
  rw [stampAt, Grid.fine_point, ← zero_add (i:ℝ), stamp_add_int, stamp,
    mul_zero, Real.sin_zero, mul_zero, zero_pow (by positivity)]

theorem stampAt_index (y m : ℕ) (hm : 0 < m) {q r : ℝ}
    (hne : grid.index y q ≠ grid.index y r) :
    |stampAt y m q| ≤ 20 * m * (|q - r| / grid.width y) := by
  obtain ⟨i,hi⟩ : ∃ i, |q - grid.point y i| ≤ |q-r| := by
    rcases lt_or_gt_of_ne hne with h|h
    · refine ⟨grid.index y r, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (grid.index_lt_iff.mp h).le)]
      exact (neg_le_neg (sub_le_sub_left (grid.point_index_le y r) _)).trans (neg_le_abs _)
    · refine ⟨grid.index y q, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (grid.point_index_le y q))]
      exact (sub_le_sub_left (grid.index_lt_iff.mp h).le _).trans (le_abs_self _)
  have s := stampAtLip y m q (grid.point y i)
  rw [stampAt_point y m hm, sub_zero] at s
  exact s.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hi (grid.width_pos y).le) (by positivity))

theorem stampedLip (y m : ℕ) (hm : 0 < m) (bits : ℤ → Bool) (q q' : ℝ) :
    ‖stamped y m bits q - stamped y m bits q'‖ ≤ 20 * m * (|q - q'| / grid.width y) := by
  unfold stamped tileValue
  split_ifs with h h' h' <;> simp only [mul_zero, mul_one, zero_sub, sub_zero,
    ← Complex.ofReal_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_zero]
  · exact stampAtLip ..
  · exact stampAt_index y m hm (fun e => h' (e ▸ h))
  · rw [abs_sub_comm]
    exact stampAt_index y m hm (fun e => h (e ▸ h'))
  · have := grid.width_pos y
    positivity

theorem stampAt_unit (y m : ℕ) (q : ℝ) : |stampAt y m q| ≤ 1 := abs_stamp_le ..

theorem tile_unit (y : ℕ) (bits : ℤ → Bool) (q : ℝ) : ‖tileValue y bits q‖ ≤ 1 := by
  unfold tileValue
  split <;> simp

theorem stamped_unit (y m : ℕ) (bits : ℤ → Bool) (q : ℝ) : ‖stamped y m bits q‖ ≤ 1 := by
  rw [stamped, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (stampAt_unit ..)).trans (tile_unit ..)

theorem stampAt_mb (y m : ℕ) : MB (fun q => stampAt y m q) := by
  constructor
  · apply Continuous.measurable
    unfold stampAt stamp Grid.wide Grid.fine
    fun_prop
  · exact ⟨1, fun x => (Complex.norm_real _).trans_le (stampAt_unit ..)⟩

theorem tile_mb (y : ℕ) (bits : ℤ → Bool) : MB (tileValue y bits) := by
  have hi : Measurable (grid.index y) :=
    Monotone.measurable (fun _ _ e => grid.le_index_iff.mpr ((grid.point_index_le ..).trans e))
  exact ⟨(measurable_of_countable (f := fun i => if bits i then (1:ℂ) else 0)).comp hi,
    1, tile_unit y bits⟩

theorem stamped_mb (y m : ℕ) (bits : ℤ → Bool) : MB (stamped y m bits) :=
  (stampAt_mb ..).mul (tile_mb ..)

theorem stamped_supp {y : ℕ} (m : ℕ) {bits : ℤ → Bool} (hb : BitsFit y bits)
    {q : ℝ} (hn : stamped y m bits q ≠ 0) :
    |q - 1| ≤ grid.radius y := by
  unfold stamped tileValue at hn
  split at hn
  next h =>
    obtain ⟨l,r⟩ := hb _ h
    rw [Grid.le_index_iff, Grid.point_zero] at l
    rw [Grid.index_lt_iff, Grid.point_count] at r
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr r.le, sub_le_comm.mp l⟩
  exact False.elim (hn (mul_zero _))

theorem hetero_mb (y : ℕ) : MB (fun q => hetero (grid.fine y q)) := by
  have hf : Measurable (grid.fine y) := (measurable_id'.sub_const _).div_const _
  exact ⟨continuous_hetero.measurable.comp hf, 1, fun _ => (norm_hetero _).le⟩

end

/-! ## Scale tools -/

section

variable {B : Budget} {x y z : Hy ℝ} {a b c : Hy ℂ}

lemma nle (h : Ev (‖a‖ ≤ x)) (g : x ≲[B] y) : ‖a‖ ≲[B] y :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) h) g

lemma ntri (h : ‖a-b‖ ≲[B] x) (g : ‖b-c‖ ≲[B] x) : ‖a-c‖ ≲[B] x :=
  nle (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..)) (h.add g)

lemma nunit (h : Ev (‖a‖ ≤ 1)) : ‖a‖ ≲[B] 1 := nle h .rfl

lemma ale (h : Ev (|x| ≤ y)) (g : y ≲[B] z) : x ≲[B] z :=
  Budget.Bound.trans (.of_abs_le (h.mono fun h => h.trans (le_abs_self _))) g

lemma eq_bd (g : y ≲[B] z) (h : Ev (x = y)) : x ≲[B] z :=
  Budget.Bound.trans (.of_ev_eq h) g

end

section
open scoped Ultra.Grow
variable [Scale]

lemma level1300 : level 1300 ≤ CPU.sub := (level_mono (by decide)).trans level_le_sub

lemma std_bd {x : Hy ℝ} (h : Std YY x) : x ≲[CPU.sub] 1 :=
  h.level_bound.mono level_le_sub

lemma rp1 (h : Scale.Ok) : hh ^ (2*ι) ≲[CPU.sub] hh ^ ι :=
  h.rpow_le (by upar)

lemma ratio (h : Scale.Ok) {x y a b c : Hy ℝ}
    (hx : x ≲[sub] hh ^ a) (hy : hh ^ b ≲[sub] y)
    (he : Ev (c ≤ a-b)) : x / y ≲[sub] hh ^ c := by
  ugrow [hx, hy, h.pos, h.rpow_le he]

lemma times (h : Scale.Ok) {x y a b c : Hy ℝ}
    (hx : x ≲[sub] hh ^ a) (hy : y ≲[sub] hh ^ b)
    (he : Ev (c ≤ a+b)) : x * y ≲[sub] hh ^ c :=
  (hx.mul hy).trans (eq_bd (h.rpow_le he) (h.pos.mono fun hp => (Real.rpow_add hp ..).symm))

lemma lt_cost (h : Scale.Ok) {x y a b : Hy ℝ}
    (hx : x ≲[sub] hh ^ a) (hy : hh ^ b ≲[sub] y) (ha : Std YY a) (hb : Std YY b)
    (he : Ev (b < a)) (hy0 : Ev (0 < y)) : Ev (x < y) := by
  have hs := (h.rpow_lt_rpow ha hb).mpr he
  have hl : x ≺[sub] y := fun h => hs (hy.trans (h.trans hx))
  filter_upwards [hl.strict.lt, hy0] with i hlt hy0
  exact (le_abs_self _).trans_lt (hlt.trans_eq (abs_of_pos hy0))

variable [Cal.Device] {y : Hy ℕ}

lemma year_cost (hy : AliveYear y) {x a : Hy ℝ} (ha : Std YY a)
    (he : Ev (x = cal.h y ^ a)) : x ≐[sub] hh ^ a :=
  ⟨eq_bd ((hy.same_rpow ha).1.mono level_le_sub) he,
    ((hy.same_rpow ha).2.mono level_le_sub).trans (.of_ev_eq (he.mono Eq.symm))⟩

lemma width (hy : AliveYear y) : grid.width y ≐[sub] hh ^ (1 - σT) :=
  year_cost hy (by upar) (grid_width.all y)

lemma radius (hy : AliveYear y) : grid.radius y ≐[sub] hh ^ eR :=
  year_cost hy (by upar) (grid_radius.all y)

lemma guardWidth (hy : AliveYear y) : grid.guardWidth y ≐[sub] hh ^ (0.5:ℝ) := by
  refine year_cost hy (.const _) (.of_forall ?_)
  intro
  refine (cal.h_rpow_of_rate ?_ y).symm
  change ((128*bY : ℕ):ℝ) = _ * (256 * (bY : ℝ))
  push_cast
  ring

end

section
variable [Scale] {σ : Hy ℝ} {k : Hy Spec1} {x : Hy ℝ}

lemma ksize (K : RefKernel σ k) (h : Ev (k x ≠ 0)) :
    |x| ≲[sub] hh ^ (1-σ-2*ι) :=
  .of_le (.of_forall (abs_nonneg _)) (by
    filter_upwards [K.supp, h] with i hs hn using hs x hn)

lemma narrow [Cal.Device] {y : Hy ℕ} (hy : AliveYear y)
    (he : Ev (σ+4*ι ≤ σT)) (K : RefKernel σ k) (h : Ev (k x ≠ 0)) :
    |x| / grid.width y ≲[sub] hh ^ (2*ι) :=
  ratio hy.ok (ksize K h) (width hy).2
    (he.mono fun he => by linarith only [he])

end

section
variable [Scale] {y m : Hy ℕ} {q r : Hy ℝ}

lemma stamp_small (hm : Std YY m)
    (h : |q-r| / grid.width y ≲[sub] hh ^ (2*ι)) :
    stampAt y m q - stampAt y m r ≲[sub] hh ^ (2*ι) :=
  ale (.of_forall (stampAtLip ..))
    ((std_bd (hm.map (fun i => 20 * (i:ℝ)))).mul_left h)

lemma stamped_small (hm : Std YY m) (hp : Ev (0 < m)) (bits : Hy (ℤ → Bool))
    (h : |q-r| / grid.width y ≲[sub] hh ^ (2*ι)) :
    ‖stamped y m bits q - stamped y m bits r‖ ≲[sub] hh ^ (2*ι) :=
  nle (hp.mono fun hp => stampedLip _ _ hp ..)
    ((std_bd (hm.map (fun i => 20 * (i:ℝ)))).mul_left h)

end

/-! ## Weighted errors -/

section
open scoped ComplexConjugate
variable {B : Budget} {w X : Hy ℝ} {a a' b b' : Hy ℂ}

lemma omul (ha : ‖a‖ ≲[B] 1) (hb : ‖b‖ ≲[B] 1) : ‖a*b‖ ≲[B] 1 :=
  eq_bd (ha.mul_left hb) (.of_forall (norm_mul ..))

lemma wmul (ha : ‖a‖ ≲[B] 1) (hb : ‖b'‖ ≲[B] 1)
    (h : w * ‖a-a'‖ ≲[B] X) (g : w * ‖b-b'‖ ≲[B] X) :
    w * ‖a*b-a'*b'‖ ≲[B] X := by
  refine ale (.of_forall ?_) ((ha.mul_left g.abs).add (h.abs.mul_right hb))
  intro
  rw [abs_mul, abs_mul, abs_mul, abs_norm, abs_norm, abs_norm,
    mul_left_comm ‖a‖, mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← norm_mul, ← norm_mul, mul_sub, sub_mul]
  exact norm_sub_le_norm_sub_add_norm_sub ..

lemma wconj (h : w * ‖a-a'‖ ≲[B] X) : w * ‖conj a - conj a'‖ ≲[B] X := by
  simpa only [← map_sub, Complex.norm_conj] using h

lemma wabs4 (ha : ‖a‖ ≲[B] 1) (ha' : ‖a'‖ ≲[B] 1) (h : w * ‖a-a'‖ ≲[B] X) :
    w * ‖abs4 a - abs4 a'‖ ≲[B] X := by
  have ca : ‖conj a‖ ≲[B] 1 := eq_bd ha (.of_forall (Complex.norm_conj _))
  have ca' : ‖conj a'‖ ≲[B] 1 := eq_bd ha' (.of_forall (Complex.norm_conj _))
  exact wmul (omul (omul ha ha) ca) ca'
    (wmul (omul ha ha) ca' (wmul ha ha' h h) (wconj h)) (wconj h)

lemma wshift {w' : Hy ℝ}
    (h : w' * ‖a-b‖ ≲[B] X)
    (g : ‖w * b' - w' * b‖ ≲[B] X)
    (e : w-w' ≲[B] X)
    (ha : ‖a‖ ≲[B] 1) : w * ‖a-b'‖ ≲[B] X := by
  refine ale (.of_forall ?_) (((e.abs.mul_right ha).add h.abs).add g)
  intro
  rw [abs_mul, abs_mul, abs_norm, abs_norm, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
    ← Real.norm_eq_abs, ← Complex.norm_real, ← Complex.norm_real,
    ← Complex.norm_real, ← norm_mul, ← norm_mul, ← norm_mul, mul_sub, mul_sub,
    Complex.ofReal_sub, sub_mul, norm_sub_rev (↑w * b')]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (w' * b) _).trans
    (add_le_add (norm_sub_le_norm_sub_add_norm_sub ..) le_rfl)

end

/-! ## Seed error -/

section
variable [Cal.Device] [Scale] {y : Hy ℕ} {K : Hy Kernels}
  {f : Hy Spec1} {bits : Hy (ℤ → Bool)}

theorem seed_lift_weight (hy : AliveYear y) (K' : KernelOK K) (hf : Ev (Rapid f))
    (hfb : ∀ q : Hy ℝ, ‖f q‖ ≲[sub] 1)
    (hw : ∀ q : Hy ℝ,
      stampAt y 1 q * ‖f q - tileValue y bits q‖ ≲[sub] hh ^ ι)
    (q : Hy ℝ) :
    stampAt y 1 q * ‖spread K.lift f q - tileValue y bits q‖ ≲[sub] hh ^ ι := by
  refine K'.lift.weighted level1300 (hf.mono Rapid.mb) (fun x hx => ?_) ?_
  · have d := narrow hy (by upar) K'.lift hx
    exact wshift (hw x)
      ((stamped_small (.const 1) (.of_forall Nat.zero_lt_one) bits d).trans (rp1 hy.ok))
      ((stamp_small (.const 1) d).trans (rp1 hy.ok)) (hfb x)
  · exact (rp1 hy.ok).mul_right
      ((ale (.of_forall (stampAt_unit ..)) .rfl).mul_left (nunit (.of_forall (tile_unit ..))))

omit [Cal.Device] [Scale] in
private theorem stamp_strong [UIdx] (y : ℕ) (q : ℝ) :
    |stampAt y stampOrder q| ≤ stampAt y 1 q := by
  rw [stampAt, stampAt]
  nth_rw 1 [show stampOrder = 1*stampOrder by rw [one_mul]]
  rw [← stamp_pow, abs_pow, abs_of_nonneg (stamp_nonneg ..)]
  exact pow_le_of_le_one (stamp_nonneg ..)
    ((le_abs_self _).trans (abs_stamp_le ..)) (giant_pos _).ne'

theorem seed_error (hy : AliveYear y) (K' : KernelOK K) (hf : Ev (Rapid f))
    (hfb : ∀ q : Hy ℝ, ‖f q‖ ≲[sub] 1)
    (hw : ∀ q : Hy ℝ,
      stampAt y 1 q * ‖f q - tileValue y bits q‖ ≲[sub] hh ^ ι)
    (q : Hy ℝ) :
    ‖seed y K f q - stamped y stampOrder bits q‖ ≲[sub] hh ^ ι := by
  refine K'.s.near level1300 ?_ (fun x hx => ?_)
    ((rp1 hy.ok).mul_right (nunit (.of_forall (stamped_unit ..))))
  · filter_upwards [hf, K'.lift.cont, K'.lift.int] with i hf hc hi
    exact (stampAt_mb ..).mul (hf.mb.spread hc.measurable hi).abs4
  · have d : |x-q| / grid.width y ≲[sub] hh ^ (2*ι) := by
      simpa only [abs_sub_comm] using narrow hy (by upar) K'.s hx
    refine ntri ?_ ((stamped_small (m := stampOrder) (by upar) (.of_forall (giant_pos _))
      bits d).trans (rp1 hy.ok))
    have s := seed_lift_weight hy K' hf hfb hw x
    refine nle (.of_forall ?_) (wabs4
      (K'.lift.bound level1300 (fun t _ => hfb t))
      (nunit (.of_forall (tile_unit ..))) s)
    intro
    have e : abs4 (tileValue y bits x) = tileValue y bits x := by
      unfold tileValue; split <;> simp
    rw [stamped, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, e]
    exact mul_le_mul_of_nonneg_right (stamp_strong ..) (norm_nonneg _)

end

/-! ## Periodic averaging -/

section
open Set
variable {k f : Spec1} {r L C : ℝ}

lemma spread_add_left (k f : Spec1) (q t : ℝ) :
    spread k f (q+t) = spread k (fun x => f (x+t)) q := by
  unfold spread
  rw [← integral_add_right_eq_self _ t]
  simp only [add_sub_add_right_eq_sub]

lemma compact_bound (q : ℝ) (hr : 0 ≤ r)
    (hs : ∀ x, r < |q-x| → f x = 0) (hb : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x‖ ≤ C * (2*r) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (q-r) (q+r)) ?_]
  · refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
      (fun x _ => hb x)).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by linarith), show q+r-(q-r) = 2*r by ring]
  · intro x hx
    apply hs
    exact lt_of_not_ge (fun h => hx
      ⟨sub_le_comm.mp (abs_sub_le_iff.mp h).1, sub_le_iff_le_add'.mp (abs_sub_le_iff.mp h).2⟩)

lemma spread_diff (hk : Integrable k) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hs : ∀ x, k x ≠ 0 → |x| ≤ r)
    (hl : ∀ x y, ‖k x - k y‖ ≤ L * |x-y|)
    (hm : MB f) (hb : ∀ x, ‖f x‖ ≤ C)
    {q q' d : ℝ} (hd : |q-q'| ≤ d) :
    ‖spread k f q - spread k f q'‖ ≤ L * d * C * (2 * (r+d)) := by
  have hd0 := (abs_nonneg _).trans hd
  unfold spread
  rw [← integral_sub (hm.integrable hk q) (hm.integrable hk q')]
  apply compact_bound q (add_nonneg hr hd0)
  · intro x h
    have hq : k (q-x) = 0 := by
      by_contra hn
      exact h.not_ge ((hs _ hn).trans (le_add_of_nonneg_right hd0))
    have hq' : k (q'-x) = 0 := by
      by_contra hn
      exact h.not_ge ((abs_sub_le ..).trans ((add_le_add hd (hs _ hn)).trans_eq (add_comm ..)))
    rw [hq, hq', sub_self]
  · intro x
    rw [← sub_mul, norm_mul]
    refine mul_le_mul ((hl ..).trans ?_) (hb x) (norm_nonneg _) (mul_nonneg hL hd0)
    rw [sub_sub_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left hd hL

lemma spread_mean (hk : Integrable k) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hs : ∀ x, k x ≠ 0 → |x| ≤ r)
    (hl : ∀ x y, ‖k x - k y‖ ≤ L * |x-y|)
    (hm : MB f) (hb : ∀ x, ‖f x‖ ≤ C)
    {d : ℝ} (hd : 0 ≤ d) {m : ℂ}
    (hav : ∀ x, ∫ s in Ioc (0:ℝ) 1, f (x+d*s) = m) (q : ℝ) :
    ‖spread k f q - (∫ x, k x) * m‖ ≤ L * d * C * (2 * (r+d)) := by
  let I := Ioc (0:ℝ) 1
  let a := fun s x => k (q-x) * f (x+d*s)
  have ki : Integrable (fun x => k (q-x)) := by
    simpa only [mul_one] using (MB.const 1).integrable hk q
  have h : Integrable (Function.uncurry a) ((volume.restrict I).prod volume) :=
    (ki.comp_snd _).mul_bdd
      (hm.meas.comp (measurable_snd.add
        (measurable_const.mul measurable_fst))).aestronglyMeasurable
      (.of_forall (fun _ => hb _))
  have hI : volume.real I = 1 := by rw [Real.volume_real_Ioc_of_le zero_le_one, sub_zero]
  have h1 : ∫ _ in I, spread k f q = spread k f q := by
    rw [setIntegral_const, hI, one_smul]
  have h2 : ∫ s in I, ∫ x, a s x = (∫ x, k x) * m := by
    rw [integral_integral_swap h]
    simp only [a, I, integral_const_mul, hav]
    exact spread_const k m q
  have hi : Integrable (fun s => ∫ x, a s x) (volume.restrict I) := h.integral_prod_left
  rw [← h1, ← h2, ← integral_sub (integrable_const _) hi]
  have est : ∀ s ∈ I, ‖spread k f q - ∫ x, a s x‖ ≤ L * d * C * (2*(r+d)) := by
    intro s js
    change ‖spread k f q - spread k (fun x => f (x+d*s)) q‖ ≤ _
    rw [← spread_add_left]
    apply spread_diff hk hr hL hs hl hm hb
    rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hd js.1.le)]
    exact mul_le_of_le_one_right hd js.2
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top est).trans_eq ?_
  rw [hI, mul_one]

end

section
open Set

def toneCore (m : ℕ) (t u : ℝ) : ℂ :=
  if ⌊u⌋ % 4 = 0 then hetero u * stamp m t u else 0

lemma tone_periodic (m : ℕ) (t : ℝ) : Function.Periodic (toneCore m t) 4 := by
  intro u
  have h : Complex.I^(4:ℤ) = 1 := Complex.I_pow_four
  unfold toneCore
  rw [show (4:ℝ) = (4:ℤ) by norm_num, Int.floor_add_intCast, Int.add_emod_right,
    hetero_add_int, stamp_add_int, h, mul_one]

lemma tone_integral (m : ℕ) (t : ℝ) :
    ∫ u in (0:ℝ)..4, toneCore m t u = decodeCoeff m t := by
  rw [intervalIntegral.integral_of_le (by norm_num), decodeCoeff,
    intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico
    (Ico_subset_Ico_right (show (1:ℝ) ≤ 4 by norm_num)) ?_).trans ?_
  · rintro u ⟨⟨hu,hu'⟩,hn⟩
    have hl : (1:ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by
      push_cast; exact le_of_not_gt fun h => hn ⟨hu,h⟩)
    have hr : ⌊u⌋ < 4 := Int.floor_lt.mpr (by push_cast; exact hu')
    exact ite_eq_right (by omega)
  · apply setIntegral_congr_fun measurableSet_Ico
    intro u hu
    exact ite_eq_left (by rw [Int.floor_eq_zero_iff.mpr hu]; rfl)

lemma tone_scaled (m : ℕ) (t u : ℝ) :
    ∫ s in (0:ℝ)..1, toneCore m t (u + 4*s) = decodeCoeff m t / 4 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => toneCore m t (u+x))
      (show (4:ℝ) ≠ 0 by norm_num), mul_one, mul_zero,
    intervalIntegral.integral_comp_add_left, add_zero,
    (tone_periodic _ _).intervalIntegral_add_eq _ 0, zero_add, tone_integral,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_inv_mul]

variable [UIdx] (y : ℕ) (g : ℂ) (t : ℝ)

def tone (q : ℝ) : ℂ := g * toneCore finalM t (grid.fine y q)

lemma tone_av (q : ℝ) :
    ∫ s in Ioc (0:ℝ) 1, tone y g t (q + 4*grid.width y*s) =
      g * decodeCoeff finalM t / 4 := by
  have e (s : ℝ) : grid.fine y (q + 4*grid.width y*s) = grid.fine y q + 4*s := by
    unfold Grid.fine
    rw [add_sub_right_comm, add_div, mul_right_comm, mul_div_cancel_right₀ _
      (grid.width_pos y).ne']
  simp only [tone, e]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, tone_scaled,
    mul_div_assoc]

lemma tone_bound (q : ℝ) : ‖tone y g t q‖ ≤ ‖g‖ := by
  rw [tone, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  unfold toneCore
  split
  · rw [norm_mul, norm_hetero, one_mul, Complex.norm_real]
    exact abs_stamp_le ..
  · simp

lemma tone_mb : MB (tone y g t) := by
  refine ⟨?_, ‖g‖, tone_bound y g t⟩
  have hi : Measurable (Int.floor : ℝ → ℤ) :=
    Monotone.measurable Int.floor_mono
  have hm : Measurable (toneCore finalM t) := by
    apply Measurable.ite (hi (Set.to_countable {i : ℤ | i % 4 = 0}).measurableSet)
    · apply Continuous.measurable
      have := continuous_hetero
      unfold stamp
      fun_prop
    · exact measurable_const
  exact (hm.comp ((measurable_id'.sub_const _).div_const _)).const_mul g

lemma fine_floor (q : ℝ) : ⌊grid.fine y q⌋ = grid.index y q := by
  rw [Grid.fine, Grid.point_zero]
  rfl

def voice (bits : ℤ → Bool) (q : ℝ) : ℂ :=
  g * hetero (grid.fine y q) * stamped y finalM bits q

lemma voice_diff {bits : ℤ → Bool} {q : ℝ}
    (h : bits (grid.index y q) = true ↔ grid.index y q % 4 = 0) :
    ‖voice y g bits q - tone y g t q‖ ≤
      ‖g‖ * (10 * finalM * |(|grid.wide y q|) - t|) := by
  rw [tone, toneCore, fine_floor, voice, stamped, tileValue]
  by_cases e : bits (grid.index y q) = true
  · rw [ite_eq_left e, ite_eq_left (h.mp e), mul_one, ← mul_assoc, ← mul_sub, norm_mul,
      norm_mul, norm_hetero, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have ha : stampAt y finalM q = stamp finalM |grid.wide y q| (grid.fine y q) := by
      rw [stampAt]
      cases abs_cases (grid.wide y q) with
      | inl h => rw [h.1]
      | inr h => rw [h.1, stamp_neg]
    rw [ha]
    simpa only [sub_self, abs_zero, add_zero] using
      stampLip finalM |grid.wide y q| t (grid.fine y q) (grid.fine y q)
  · rw [ite_eq_right e, ite_eq_right (mt h.mpr e), mul_zero, mul_zero, mul_zero, sub_self, norm_zero]
    positivity

lemma voice_bound (bits : ℤ → Bool) (q : ℝ) : ‖voice y g bits q‖ ≤ ‖g‖ := by
  rw [voice, norm_mul, norm_mul, norm_hetero, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (stamped_unit ..)

lemma voice_mb (bits : ℤ → Bool) : MB (voice y g bits) :=
  ((hetero_mb y).smul g).mul (stamped_mb ..)

end

section
variable [Cal.Device] [Scale] {y : Hy ℕ} {K : Hy Kernels} {g z : Hy ℂ}

theorem tone_est (hy : AliveYear y) (kf : RefKernel σF K.f)
    (hg : ‖g‖ ≲[sub] 1) (hz : ‖z‖ ≲[sub] 1)
    {t : Hy ℝ} (he : Ev (g * decodeCoeff finalM t / 4 = z))
    (q : Hy ℝ) :
    ‖spread K.f (tone y g t) q - z‖ ≲[sub] hh ^ (2*ι) := by
  let r : Hy ℝ := hh ^ (1-σF-2*ι)
  let d : Hy ℝ := 4 * grid.width y
  let L : Hy ℝ := hh ^ (-2*(1-σF) - 2*ι)
  refine ntri (b := (∫ x, K.f x) * z) ?_ ?_
  · have h : Ev (‖spread K.f (tone y g t) q - (∫ x, K.f x) * z‖ ≤
        L*d*‖g‖*(2*(r+d))) := by
      filter_upwards [kf.int, kf.supp, kf.lip, hy.ok.pos, he] with i ki ks kl hp he
      exact spread_mean ki (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _) ks kl
        (tone_mb ..) (tone_bound _ _ _) (mul_nonneg (by norm_num) (grid.width_pos y).le)
        (fun x => (tone_av ..).trans he) q
    have hd : d ≲[sub] hh ^ (1-σT) :=
      (Budget.Bound.const 4).mul_left (width hy).1
    have hr : r+d ≲[sub] hh ^ (1-σF-2*ι) :=
      Budget.Bound.rfl.add (hd.trans (hy.ok.rpow_le (by upar)))
    have hL : L*d ≲[sub] hh ^ ((-2*(1-σF)-2*ι)+(1-σT)) :=
      times hy.ok .rfl hd (.of_forall le_rfl)
    exact nle h (times hy.ok (hL.mul_right hg) ((Budget.Bound.const 2).mul_left hr)
      (by upar))
  · simp only [← sub_one_mul, norm_mul]
    exact (nle kf.mass .rfl).mul_right hz

/-- Leading exit on a locally four-periodic marking. -/
theorem exit_est (hy : AliveYear y) (K' : KernelOK K)
    (hg : ‖g‖ ≲[sub] 1) (hz : ‖z‖ ≲[sub] 1)
    {t : Hy ℝ} (he : Ev (g * decodeCoeff finalM t / 4 = z))
    {bits : Hy (ℤ → Bool)} {q : Hy ℝ}
    (h : ∀ x : Hy ℝ, Ev (K.f (q-x) ≠ 0) →
      Ev (bits (grid.index y x) = true ↔ grid.index y x % 4 = 0) ∧
      |grid.wide y x| - t ≲[sub] hh ^ (2*ι)) :
    ‖exitTarget y K g bits q - z‖ ≲[sub] hh ^ (2*ι) := by
  refine ntri ?_ (tone_est hy K'.f hg hz he q)
  refine eq_bd (K'.f.bound level1300 (f := voice y g bits - tone y g t)
    (q := q) (fun x hx => ?_)) ?_
  · obtain ⟨hb,hw⟩ := h x hx
    exact nle (hb.mono fun hb => voice_diff y g t hb)
      (hg.mul_left ((std_bd (by upar)).mul_left hw.abs))
  · filter_upwards [K'.f.int] with i ki
    rw [spread_sub ki (voice_mb ..) (tone_mb ..)]
    rfl

end

/-! ## Guard -/

section
variable [UIdx] (y : ℕ)

def distEdge (q : ℝ) := |(|q - 1|) - grid.radius (y+1)|

lemma dist_le (q r : ℝ) : distEdge y q ≤ distEdge y r + |q-r| := by
  refine (abs_sub_le _ |r-1| _).trans ?_
  rw [add_comm]
  refine add_le_add le_rfl ((abs_abs_sub_abs_le_abs_sub ..).trans_eq ?_)
  rw [sub_sub_sub_cancel_right]

lemma dist_bound (q : ℝ) : |q-1| ≤ distEdge y q + grid.radius (y+1) :=
  sub_le_iff_le_add.mp (le_abs_self _)

lemma dist_eq (q : ℝ) :
    |(|grid.wide y q|) - grid.ratio| = distEdge y q / grid.radius y := by
  rw [Grid.wide, abs_div, abs_of_pos (grid.radius_pos _),
    div_sub' (grid.radius_pos y).ne', mul_comm, grid.ratio_mul, abs_div,
    abs_of_pos (grid.radius_pos _)]
  rfl

lemma radius_half : grid.radius (y+1) ≤ grid.radius y / 2 := by
  rw [← grid.ratio_mul, Grid.ratio, inv_mul_eq_div]
  refine div_le_div_of_nonneg_left (grid.radius_pos _).le zero_lt_two ?_
  exact le_self_pow₀ one_le_two grid.edge_pos.ne'

lemma index_dist (q : ℝ) :
    |q - grid.point y (grid.index y q)| ≤ grid.width y := by
  rw [abs_of_nonneg (sub_nonneg.mpr (grid.point_index_le y q)), sub_le_iff_le_add',
    ← grid.point_add_one]
  exact (grid.lt_point_next ..).le

lemma guard_mark (hw : grid.guardWidth y < grid.radius y / 2)
    {q : ℝ} (hq : distEdge y q + grid.width y ≤ grid.guardWidth y) :
    grid.guardBit y (grid.index y q) = true ↔ grid.index y q % 4 = 0 := by
  have he : |q - 1| < grid.radius y := by
    refine (dist_bound y q).trans_lt ?_
    linarith only [radius_half y, hw, hq, grid.width_pos y]
  rw [Grid.guardBit, decide_eq_true_eq, Grid.le_index_iff, Grid.point_zero,
    Grid.index_lt_iff, Grid.point_count]
  have ⟨r,l⟩ := abs_sub_lt_iff.mp he
  refine ⟨fun h => h.2.2.1, fun h => ⟨(sub_lt_comm.mp l).le, sub_lt_iff_lt_add'.mp r,
    h, (dist_le y _ q).trans (le_trans ?_ hq)⟩⟩
  rw [abs_sub_comm]
  exact add_le_add le_rfl (index_dist y q)

def AtEdge (R : ℝ) (f : Spec1) : Prop := ∀ x, f x ≠ 0 → distEdge y x ≤ R

lemma voice_edge (g : ℂ) :
    AtEdge y (grid.guardWidth y + grid.width y) (voice y g (grid.guardBit y)) := by
  intro x hx
  have h : grid.guardBit y (grid.index y x) = true := by
    by_contra hn
    apply hx
    rw [voice, stamped, tileValue, ite_eq_right hn, mul_zero, mul_zero]
  rw [Grid.guardBit, decide_eq_true_eq] at h
  exact (dist_le ..).trans (add_le_add h.2.2.2 (index_dist y x))

lemma edge_rapid {R : ℝ} {f : Spec1} (h : AtEdge y R f) (hf : MB f) : Rapid f := by
  refine hf.rapid ((R + grid.radius (y+1)) + 1) (fun x hx => ?_)
  calc
    _ ≤ |x-1| + 1 := by simpa using abs_sub_le x 1 0
    _ ≤ _ := add_le_add ((dist_bound y x).trans (add_le_add (h x hx) le_rfl)) le_rfl

lemma edge_spread {R R' r : ℝ} {f k : Spec1} (h : AtEdge y R f)
    (hk : ∀ x, k x ≠ 0 → |x| ≤ r) (he : R+r ≤ R') :
    AtEdge y R' (spread k f) := by
  intro q hn
  contrapose! hn
  rw [spread_congr_at (g := 0) ?_, spread_zero]
  · rfl
  · intro x hx
    by_contra e
    exact hn.not_ge ((dist_le y q x).trans ((add_le_add (h x e) (hk _ hx)).trans he))

end

section
variable [Cal.Device] [Scale] {y : Hy ℕ} {K : Hy Kernels}

structure GuardSpace [UIdx] (y : ℕ) (K : Kernels) : Prop where
  wr : grid.guardWidth y < grid.radius y / 2
  tile : grid.width y ≤ grid.guardWidth y / 8
  f (x : ℝ) (hx : K.f x ≠ 0) : |x| ≤ grid.guardWidth y / 8
  lift (x : ℝ) (hx : K.lift x ≠ 0) : |x| ≤ grid.guardWidth y / 8

lemma space (hy : AliveYear y) (K' : KernelOK K) : Ev (GuardSpace y K) := by
  have small {x : Hy ℝ} (h : x ≲[sub] hh ^ (0.6:ℝ)) :
      Ev (x ≤ grid.guardWidth y / 8) :=
    (lt_cost hy.ok (h.mul_right (.const 8)) (guardWidth hy).2
      (.const _) (.const _) (by upar) (.of_forall (grid.guardWidth_pos _))).mono
      (fun h => (lt_div_iff₀ (by norm_num)).mpr h |>.le)
  have k {σ : Hy ℝ} {k : Hy Spec1} (he : Ev (0.6 ≤ 1-σ-2*ι))
      (hk : RefKernel σ k) : Ev (∀ x, k x ≠ 0 → |x| ≤ grid.guardWidth y / 8) :=
    ev_forall.mpr (fun _ => ev_imp.mpr (fun h =>
      small ((ksize hk h).trans (hy.ok.rpow_le he))))
  have w := lt_cost hy.ok ((guardWidth hy).1.mul_right (.const 2)) (radius hy).2
    (.const _) (by upar) (by upar) (.of_forall (grid.radius_pos _))
  filter_upwards [w, small ((width hy).1.trans (hy.ok.rpow_le (by upar))),
    k (by upar) K'.f, k (by upar) K'.lift] with i w t f l
  exact ⟨(lt_div_iff₀ zero_lt_two).mpr w, t, f, l⟩

omit [Scale] [Cal.Device] in
lemma guard_gain : ‖grid.guardGain finalM‖ ≲[level 1300] 1 := by
  have hg : Std 1300 grid := std_grid.mono (by decide)
  have hm : Std 1300 finalM := by upar
  exact (hg.map₂ hm (fun x m => ‖x.guardGain m‖)).level_bound

lemma guard_supp (hy : AliveYear y) (K' : KernelOK K) :
    Ev (AtEdge y (1.5 * grid.guardWidth y) (guardTarget y K)) := by
  filter_upwards [space hy K'] with i sp
  refine edge_spread y (voice_edge y _) sp.f ?_
  linarith only [sp.tile, grid.guardWidth_pos y]

omit [Cal.Device] in
lemma guard_mb (y : Hy ℕ) (K' : KernelOK K) : Ev (MB (guardTarget y K)) := by
  filter_upwards [K'.f.cont, K'.f.int] with i hc hi
  exact (voice_mb ..).spread hc.measurable hi

lemma guard_one (hy : AliveYear y) (K' : KernelOK K) {q : Hy ℝ}
    (hq : Ev (distEdge y q ≤ 3 / 4 * grid.guardWidth y)) :
    ‖guardTarget y K q - 1‖ ≲[sub] hh ^ (2*ι) := by
  refine exit_est hy K' (t := grid.ratio) (guard_gain.mono level1300)
    (.const ‖(1:ℂ)‖) (.of_forall ?_) (fun x hx => ?_)
  · intro
    have h := decodeCoeff_ne finalM
      ((abs_of_pos grid.ratio_pos).trans_lt grid.ratio_lt)
    rw [Grid.guardGain, div_mul_cancel₀ _ h, div_self (by norm_num)]
  · have he : Ev (distEdge y x + grid.width y ≤ grid.guardWidth y) := by
      filter_upwards [hq, hx, space hy K'] with i hq hx sp
      have hd := dist_le y x q
      rw [abs_sub_comm] at hd
      linarith only [hd, hq, sp.f _ hx, sp.tile]
    constructor
    · filter_upwards [space hy K', he] with i sp he using guard_mark y sp.wr he
    · refine ale ?_ (ratio hy.ok (guardWidth hy).1 (radius hy).2 (by upar))
      filter_upwards [he] with i he
      rw [dist_eq]
      exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (grid.width_pos _).le).trans he)
        (grid.radius_pos _).le

theorem guard_good (hy : AliveYear y) (K' : KernelOK K) :
    GuardOK y (guardTarget y K) where
  rapid := by
    filter_upwards [guard_supp hy K', guard_mb y K'] with i hs hm using edge_rapid y hs hm
  bound _ := K'.f.bound le_rfl (fun _ _ => nle (.of_forall (voice_bound ..)) guard_gain)
  supp := by
    filter_upwards [guard_supp hy K'] with i hs
    intro x hx
    exact (hs x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) (grid.guardWidth_pos y).le)
  one _ hq := guard_one hy K' (hq.mono fun h =>
    h.trans (by linarith only [grid.guardWidth_pos y]))

theorem lift_good (hy : AliveYear y) (K' : KernelOK K) :
    GuardOK y (spread K.lift (guardTarget y K)) := by
  have hs : Ev (AtEdge y (2*grid.guardWidth y) (spread K.lift (guardTarget y K))) := by
    filter_upwards [guard_supp hy K', space hy K'] with i h sp
    exact edge_spread y h sp.lift (by linarith only [grid.guardWidth_pos y])
  refine ⟨?_, fun q => ?_, hs, fun q hq => ?_⟩
  · filter_upwards [hs, guard_mb y K', K'.lift.cont, K'.lift.int] with i hs hm hc hi
    exact edge_rapid y hs (hm.spread hc.measurable hi)
  · exact K'.lift.bound le_rfl (fun x _ => (guard_good hy K').bound x)
  · refine K'.lift.near level1300 (guard_mb y K') (fun x hx => guard_one hy K' ?_)
      (Budget.Bound.rfl.mul_right (.const _))
    change Ev (distEdge y q ≤ _) at hq
    filter_upwards [hq, hx, space hy K'] with i hq hx sp
    have d := dist_le y x q
    rw [abs_sub_comm] at d
    linarith only [d, hq, sp.lift _ hx, grid.guardWidth_pos y]

end

theorem make : StampAPI where
  stamp_lip := stampLip
  stampAt_lip := stampAtLip
  stamped_lip := stampedLip
  guard_ok := guard_good
  lifted_guard_ok := lift_good
  seed_error hy K' := Stamps.seed_error hy K'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Stamps.make

/-! ## Scalar reset estimate

Close to stamped bits the aligned leading formula returns
new stamps with quadratically improved error. -/

def repaint (t z : ℂ) : ℂ :=
  4/3 * t^12 * abs4 z - 1/3 * abs4 (abs4 z)

section

open scoped ComplexConjugate

lemma abs4_twice (z : ℂ) : abs4 (abs4 z) = (abs4 z)^4 := by
  have h : conj (abs4 z) = abs4 z := by
    simp only [abs4, map_mul, starRingEnd_self_apply]
    ring
  rw [abs4, h]
  ring

lemma abs4_real (x : ℝ) : abs4 x = (x : ℂ)^4 := by
  rw [abs4, Complex.conj_ofReal]
  ring

lemma repaint_diff (t z : ℂ) :
    repaint t z - t^16 =
      ((abs4 z - t^4) * (abs4 z - t^4)) *
        ((-1/3) * ((abs4 z)^2 + 2 * t^4 * abs4 z + 3 * t^8)) := by
  rw [repaint, abs4_twice]
  ring

variable {B : Budget} {x y : Hy ℝ} {z z' : Hy ℂ}

lemma cmul (h : ‖z‖ ≲[B] x) (h' : ‖z'‖ ≲[B] y) :
    ‖z*z'‖ ≲[B] x*y :=
  eq_bd (h.mul h') (.of_forall (norm_mul ..))

lemma cmul_left (h : ‖z‖ ≲[B] 1) (h' : ‖z'‖ ≲[B] x) :
    ‖z*z'‖ ≲[B] x :=
  eq_bd (h.mul_left h') (.of_forall (norm_mul ..))

lemma cmul_right (h : ‖z‖ ≲[B] x) (h' : ‖z'‖ ≲[B] 1) :
    ‖z*z'‖ ≲[B] x :=
  eq_bd (h.mul_right h') (.of_forall (norm_mul ..))

lemma cconj (h : ‖z‖ ≲[B] x) : ‖conj z‖ ≲[B] x :=
  eq_bd h (.of_forall (Complex.norm_conj _))

lemma cadd (h : ‖z‖ ≲[B] x) (h' : ‖z'‖ ≲[B] x) : ‖z+z'‖ ≲[B] x :=
  nle (.of_forall (norm_add_le ..)) (h.add h')

lemma csub (h : ‖z‖ ≲[B] x) (h' : ‖z'‖ ≲[B] x) : ‖z-z'‖ ≲[B] x :=
  nle (.of_forall (norm_sub_le ..)) (h.add h')

lemma opow (h : ‖z‖ ≲[B] 1) (n : ℕ) : ‖z^n‖ ≲[B] 1 := by
  simpa only [norm_pow, one_pow] using h.pow n

lemma oconst (t : ℂ) : ‖t‖ ≲[B] 1 := .const _

lemma oabs4 (h : ‖z‖ ≲[B] 1) : ‖abs4 z‖ ≲[B] 1 :=
  omul (omul (omul h h) (cconj h)) (cconj h)

lemma diff4 (h : ‖z‖ ≲[B] 1) (h' : ‖z'‖ ≲[B] 1)
    (d : ‖z-z'‖ ≲[B] x) : ‖abs4 z - abs4 z'‖ ≲[B] x := by
  simpa only [one_mul] using wabs4 h h' ((Budget.Bound.const 1).mul_left d)

lemma repaint_zero {t : Hy ℂ}
    (ht : ‖t‖ ≲[B] 1) (hz : ‖z‖ ≲[B] 1) (d : ‖z‖ ≲[B] x) :
    ‖repaint t z‖ ≲[B] x*x := by
  have a : ‖abs4 z‖ ≲[B] x*x :=
    cmul_right (cmul_right (cmul d d) (cconj hz)) (cconj hz)
  have b := oabs4 hz
  have a' : ‖abs4 (abs4 z)‖ ≲[B] x*x :=
    cmul_right (cmul_right (cmul_right a b) (cconj b)) (cconj b)
  exact csub (cmul_left (omul (oconst _) (opow ht 12)) a) (cmul_left (oconst _) a')

lemma repaint_one {t : Hy ℝ}
    (ht : ‖(t : ℂ)‖ ≲[B] 1) (hz : ‖z‖ ≲[B] 1) (d : ‖z-t‖ ≲[B] x) :
    ‖repaint t z - (t : ℂ)^16‖ ≲[B] x*x := by
  have s := diff4 hz ht d
  simp only [abs4_real] at s
  have b := oabs4 hz
  simp only [repaint_diff]
  exact cmul_right (cmul s s)
    (omul (oconst _) (cadd
      (cadd (opow b 2) (omul (omul (oconst _) (opow ht 4)) b))
      (omul (oconst _) (opow ht 8))))

end

lemma stampM_step [UIdx] (j : ℕ) : stampM (j+1) = stampM j * 16 := by
  unfold stampM
  rw [pow_succ, ← mul_assoc]

lemma stampM_pos [UIdx] (j : ℕ) : 0 < stampM j :=
  Nat.mul_pos (giant_pos _) (pow_pos (by decide) _)

lemma stampM_std {j : Hy ℕ} (hj : Std YY j) : Std YY (stampM j) :=
  (show Std YY stampOrder by upar).map₂ hj (fun m j => m * 16^j)

lemma stamped_ok {B : Budget} (y j : Hy ℕ) (bits : Hy (ℤ → Bool)) (q : Hy ℝ) :
    ‖stamped y (stampM j) bits q‖ ≲[B] 1 :=
  nunit (.of_forall (stamped_unit ..))

lemma repaint_stamped {B : Budget} {y j : Hy ℕ} {bits : Hy (ℤ → Bool)}
    {x q : Hy ℝ} {z : Hy ℂ} (hz : ‖z‖ ≲[B] 1)
    (d : ‖z - stamped y (stampM j) bits q‖ ≲[B] x) :
    ‖repaint (stampAt y (stampM j) q) z - stamped y (stampM (j+1)) bits q‖ ≲[B] x*x := by
  have ht : ‖(stampAt y (stampM j) q : ℂ)‖ ≲[B] 1 :=
    nunit (.of_forall ((Complex.norm_real _).trans_le (stampAt_unit ..)))
  by_cases h : Ev (bits (grid.index y q) = true)
  · refine eq_bd (repaint_one ht hz (eq_bd d ?_)) ?_
    · filter_upwards [h] with i hi
      rw [stamped, tileValue, ite_eq_left hi, mul_one]
    · filter_upwards [h] with i hi
      rw [stamped, tileValue, ite_eq_left hi, mul_one]
      rw [stampM_step]
      simp only [stampAt, ← stamp_pow, Complex.ofReal_pow]
  · refine eq_bd (repaint_zero ht hz (eq_bd d ?_)) ?_ <;>
      filter_upwards [ev_not.mpr h] with i hi <;>
      rw [stamped, tileValue, ite_eq_right hi, mul_zero, sub_zero]

lemma stamped_last [UIdx] (y : ℕ) (bits : ℤ → Bool) (q : ℝ) :
    abs4 (stamped y (stampM cpOrder) bits q) = stamped y finalM bits q := by
  unfold stamped
  by_cases h : bits (grid.index y q) = true
  · rw [tileValue, ite_eq_left h, mul_one, mul_one, abs4_real, finalM, mul_comm 4]
    simp only [stampAt, ← stamp_pow, Complex.ofReal_pow]
  · rw [tileValue, ite_eq_right h, mul_zero, mul_zero, abs4_zero]

section
variable [Cal.Device] [Scale] {y j : Hy ℕ} {K : Hy Kernels} {bits : Hy (ℤ → Bool)}
  {f : Hy Spec1} {x z : Hy ℝ}

theorem preserve (hy : AliveYear y)
    {σ : Hy ℝ} {k : Hy Spec1} (he : Ev (σ+4*ι ≤ σT)) (K : RefKernel σ k)
    (hj : Std YY j) (hf : Ev (MB f)) (hx : hh ^ (2*ι) ≲[sub] x)
    (h : ∀ q : Hy ℝ, ‖f q - stamped y (stampM j) bits q‖ ≲[sub] x) (q : Hy ℝ) :
    ‖spread k f q - stamped y (stampM j) bits q‖ ≲[sub] x := by
  refine K.near level1300 hf (fun r hr => ntri (h r) ?_) (hx.mul_right (stamped_ok ..))
  refine (stamped_small (stampM_std hj) (.of_forall (stampM_pos _)) bits ?_).trans hx
  simpa only [abs_sub_comm] using narrow hy he K hr

theorem reset (hy : AliveYear y) (K' : KernelOK K)
    (hj : Std YY j) (hf : Ev (MB f)) (hf' : ∀ q : Hy ℝ, ‖f q‖ ≲[sub] 1)
    (hx : hh ^ (2*ι) ≲[sub] x) (hz : hh ^ (2*ι) ≲[sub] z)
    (hxx : x*x ≲[sub] z)
    (h : ∀ q : Hy ℝ, ‖f q - stamped y (stampM j) bits q‖ ≲[sub] x) (q : Hy ℝ) :
    ‖leadReset y K j f q - stamped y (stampM (j+1)) bits q‖ ≲[sub] z := by
  refine preserve hy (by upar) K'.s (hj.map (·+1)) ?_ hz (fun r => ?_) q
  · filter_upwards [K'.lift.cont, K'.lift.int, hf] with i hc hi hf
    have a := (hf.spread hc.measurable hi).abs4
    exact ((((stampAt_mb ..).pow 12).smul _).mul a).sub (a.abs4.smul _)
  · exact (repaint_stamped (K'.lift.bound level1300 (fun _ _ => hf' _))
      (preserve hy (by upar) K'.lift hj hf hx h r)).trans hxx

lemma reset_exact (hy : AliveYear y) (K' : KernelOK K)
    (hj : Std YY j) (bits : Hy (ℤ → Bool)) (q : Hy ℝ) :
    ‖leadReset y K j (stamped y (stampM j) bits) q -
      stamped y (stampM (j+1)) bits q‖ ≲[sub] hh ^ (2*ι) := by
  refine reset hy K' hj (.of_forall (stamped_mb ..)) (stamped_ok _ _ _) .rfl .rfl
    (times hy.ok .rfl .rfl (by upar)) (fun _ => ?_) q
  simp only [sub_self, norm_zero]
  exact .zero

theorem exit_exact (hy : AliveYear y) (K' : KernelOK K)
    {g : Hy ℂ} (hg : ‖g‖ ≲[sub] 1) (bits : Hy (ℤ → Bool)) (q : Hy ℝ) :
    ‖leadExit y K g (stamped y (stampM cpOrder) bits) q - exitTarget y K g bits q‖ ≲[sub]
      hh ^ (2*ι) := by
  let f : Hy Spec1 := stamped y (stampM cpOrder) bits
  let v : Hy Spec1 := fun r => g * hetero (grid.fine y r) * abs4 (spread K.lift f r)
  have hf : Ev (MB f) := .of_forall (stamped_mb ..)
  have hf' (r : Hy ℝ) : ‖f r‖ ≲[sub] 1 := stamped_ok ..
  refine eq_bd (K'.f.bound level1300 (f := v - voice y g bits)
    (q := q) (fun r _ => ?_)) ?_
  · have d : ‖spread K.lift f r - f r‖ ≲[sub] hh ^ (2*ι) := by
      refine preserve hy (by upar) K'.lift (by upar) hf .rfl (fun _ => ?_) r
      simp only [f, sub_self, norm_zero]
      exact .zero
    have e := diff4 (K'.lift.bound level1300 (fun _ _ => hf' _)) (hf' r) d
    have b : ‖g * hetero (grid.fine y r)‖ ≲[sub] 1 :=
      omul hg (.of_ev_eq (.of_forall (norm_hetero _)))
    refine eq_bd (cmul_left b e) (.of_forall ?_)
    intro
    simp only [v, f, stamped_last, mul_sub, Pi.sub_apply, voice]
  · filter_upwards [hf, K'.lift.cont, K'.lift.int, K'.f.int] with i hf hc hi hfi
    have hv : MB v :=
      ((hetero_mb y).smul g).mul (hf.spread hc.measurable hi).abs4
    rw [spread_sub hfi hv (voice_mb ..)]
    rfl

end

/-! ## Print gain at the center

The leading calibration uses this test on a sublattice
(all tiles divisible by four marked).
-/

section

def fourth [UIdx] (y : ℕ) (i : ℤ) : Bool :=
  decide (0 ≤ i ∧ i < grid.count y ∧ i % 4 = 0)

lemma fourth_fit [UIdx] (y : ℕ) : BitsFit y (fourth y) :=
  fun _ h => let ⟨l,r,_⟩ := of_decide_eq_true h; ⟨l,r⟩

lemma fourth_inner [UIdx] {y : ℕ} {q : ℝ} (hq : |q-1| < grid.radius y) :
    fourth y (grid.index y q) = true ↔ grid.index y q % 4 = 0 := by
  rw [fourth, decide_eq_true_eq, Grid.le_index_iff, Grid.point_zero,
    Grid.index_lt_iff, Grid.point_count]
  have ⟨r,l⟩ := abs_sub_lt_iff.mp hq
  exact ⟨fun h => h.2.2, fun h => ⟨(sub_lt_comm.mp l).le, sub_lt_iff_lt_add'.mp r, h⟩⟩

lemma print_gain [Scale] : ‖printGain finalM‖ ≲[sub] 1 :=
  std_bd (by upar)

lemma q_cost [Cal.Device] [Scale] {y : Hy ℕ} (hy : AliveYear y)
    {q : Hy ℝ} (hq : q-1 ≲[sub] hh ^ β) :
    Ev (|q-1| < grid.radius y) ∧ grid.wide y q ≲[sub] hh ^ (2*ι) :=
  ⟨lt_cost hy.ok hq.abs (radius hy).2 (by upar) (by upar) (by upar)
      (.of_forall (grid.radius_pos _)),
    ratio hy.ok hq (radius hy).2 (by upar)⟩

theorem print_one [Cal.Device] [Scale] {y : Hy ℕ} {K : Hy Kernels}
    (hy : AliveYear y) (K' : KernelOK K) {q : Hy ℝ} (hq : q-1 ≲[sub] hh ^ β) :
    ‖exitTarget y K (printGain finalM) (fourth y) q - 25‖ ≲[sub] hh ^ (2*ι) := by
  refine exit_est hy K' print_gain (.const _) (t := 0) (.of_forall ?_) (fun x hx => ?_)
  · intro
    rw [printGain, div_mul_cancel₀ _ (decodeCoeff_ne _ (by norm_num))]
    norm_num
  · have d : q-x ≲[sub] hh ^ β :=
      ale (.of_forall le_rfl) ((ksize K'.f hx).trans (hy.ok.rpow_le (by upar)))
    have s : x-1 ≲[sub] hh ^ β :=
      eq_bd (hq.sub d) (.of_forall (by intro; abel))
    obtain ⟨hi,hw⟩ := q_cost hy s
    exact ⟨hi.mono fourth_inner, by simpa only [sub_zero] using hw.abs⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Stamps
