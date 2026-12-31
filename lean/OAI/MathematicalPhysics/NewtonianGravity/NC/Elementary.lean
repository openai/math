module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.At
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Elementary functions in NC

Library for the precision arguments, e.g. Paper I (`K:arithmetic`) and
Paper II (`pred:finite`).

* `RunsR` closure lemmas, also for unbounded inputs (the setting allows
  polynomial *bit* magnitudes). Note the guard conditions. For instance
  in `RunsR.exp` we need moderateness (as would be implied by successful
  numerical evaluation) of the desired output, and in `RunsR.log` we
  require separation from zero on the moderated scale.
* Then `NCAt` for the corresponding analytic germs.

As in the manuscripts, we truncate Taylor series on small domains and
sum in parallel on supplied numbers. Variants here:

* Use complex exp and log for several functions at once (in particular
  get π using the log series).
* For scaling a real input to log we don't have to compute a normalizing
  exponent: we run over the polynomial-length range of exponents
  and use a telescoping sum.
* Get sqrt from log/exp rather than Newton, and via continuity allow
  inputs near zero.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter
open scoped Real FastNormed

variable {α : Type*} {C : Ctx α} {m : Mode}
variable {x y : α → ℝ} {z : α → ℂ}

/-! ## Taylor sums on a small disk -/

private theorem guarded_natCast {K : Type} [RCLike K] {n : α → ℕ}
    (hp : ∀ a, 0 < n a) : Guarded C (fun a => ‖(n a : K)‖) :=
  (Guarded.const zero_lt_one).mono (Eventually.of_forall fun a =>
    (Nat.one_le_cast.mpr (hp a)).trans_eq (RCLike.norm_natCast _).symm)

namespace RunsR

-- Both series will have a tail bound of this form.
private theorem disk_approx {f : α → ℂ} (S : ℕ → α → ℂ)
    (hs : ∀ n, Runs m C n → C.Poly n → RunsR m C (fun a => S (n a) a))
    (he : ∀ᶠ a in C.l, ∀ n, dist (f a) (S n a) ≤ (3/4) ^ n * 4) :
    RunsR m C f := by
  refine of_approx fun k =>
    ⟨_, hs (fun a => 3 * ((C.n a + 2) ^ k + 2)) (by nc) (by nc), he.mono fun a h => ?_⟩
  refine (h _).trans ?_
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (show (3/4:ℝ) ^ 3 ≤ 2⁻¹ by est) _) (by est)).trans ?_
  rw [pow_add, inv_pow, Ctx.eps, Ctx.mag]
  est

private theorem exp_disk (hz : RunsR m C z) (h : ∀ᶠ a in C.l, ‖z a‖ ≤ 3/4) :
    RunsR m C (fun a => Complex.exp (z a)) := by
  apply disk_approx (fun n a =>
    ∑ i ∈ Finset.range (n + 1), z a ^ i / (i.factorial : ℂ))
  · intro n hn hp
    refine sum_range (by nc) (by nc) ?_
    intro _ D _ he i hi hil
    have hip : D.Poly i := (he.poly hp).mono (hil.mono fun _ => Nat.le_of_lt_succ)
    exact div (by nc) (by nc) (guarded_natCast fun _ => Nat.factorial_pos _)
  · refine h.mono fun a ha n => ?_
    rw [dist_eq_norm]
    refine (Complex.exp_bound' ?_).trans ?_
    · have : (2:ℝ) ≤ (n + 1).succ := by exact_mod_cast Nat.succ_le_succ (Nat.succ_pos n)
      est [this, ha]
    · have hfac : (1:ℝ) ≤ (n + 1).factorial := Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have hp := pow_le_pow_left₀ (norm_nonneg _) ha (n + 1)
      rw [pow_succ (3/4:ℝ)] at hp
      est [hp, hfac, pow_nonneg (by positivity : (0:ℝ) ≤ 3/4) n]

private theorem log_disk (hz : RunsR m C z) (h : ∀ᶠ a in C.l, ‖z a - 1‖ ≤ 3/4) :
    RunsR m C (fun a => Complex.log (z a)) := by
  apply disk_approx (fun n a => Complex.logTaylor (n + 1) (z a - 1))
  · intro n hn hp
    simp only [Complex.logTaylor, Finset.sum_range_succ', Nat.cast_zero, div_zero, add_zero]
    refine sum_range hn hp ?_
    intro _ D _ he i hi hil
    have hip : D.Poly i := (he.poly hp).mono (hil.mono fun _ => Nat.le_of_lt)
    exact div (by nc) (by nc) (guarded_natCast fun _ => Nat.succ_pos _)
  · refine h.mono fun a ha n => ?_
    have he := Complex.norm_log_sub_logTaylor_le n (ha.trans_lt (by est))
    rw [add_sub_cancel] at he
    rw [dist_eq_norm]
    refine he.trans ?_
    have hp := pow_le_pow_left₀ (norm_nonneg _) ha (n + 1)
    rw [pow_succ (3/4:ℝ)] at hp
    est [hp, ha, pow_nonneg (by positivity : (0:ℝ) ≤ 3/4) n]

/-! ## Scaling for exp -/

-- Scale down by a polynomial, so that we can recover exp by powering.
private theorem exp_poly {n : α → ℕ} (hn : Runs m C n) (hp : C.Poly n)
    (hz : RunsR m C z) (hb : ∀ᶠ a in C.l, ‖z a‖ ≤ n a) :
    RunsR m C (fun a => Complex.exp (z a)) := by
  let d a := 2 * n a + 1
  have hd : Runs m C d := by unfold d; nc
  have hm : RunsR m C (fun a => z a / (d a : ℂ)) :=
    hz.div (natCast hd) (guarded_natCast fun _ => Nat.succ_pos _)
  have he := hm.exp_disk (hb.mono fun a ha => by
    rw [norm_div, Complex.norm_natCast]
    simp only [d, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    est [ha])
  apply (he.pow_nat hd (by unfold d; nc)).congr
  exact Eventually.of_forall fun a => by
    have hda : (d a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simp only [← Complex.exp_nat_mul, mul_div_cancel₀ _ hda]

end RunsR

private theorem exp_nat (n : ℕ) : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
  rw [← Real.exp_nat_mul, mul_one]

theorem Moderate.exp_poly {n : α → ℕ} (hp : C.Poly n)
    (h : ∀ᶠ a in C.l, x a ≤ (n a : ℝ)) :
    Moderate C (fun a => Real.exp (x a)) :=
  ((Moderate.const (Real.exp 1)).pow hp (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mono
    (h.mono fun _ ha => (Real.exp_le_exp.mpr ha).trans_eq (exp_nat _))

namespace RunsR

/-- Evaluate real exp whenever the output is moderate. For each precision, truncate the argument
on the negative side as needed. -/
@[nc] theorem exp (hx : RunsR m C x) (hm : Moderate C (fun a => Real.exp (x a))) :
    RunsR m C (fun a => Real.exp (x a)) := by
  obtain ⟨i, hi⟩ := hm
  apply of_approx
  intro k
  let j := Max.max i k
  let n a := (C.n a + 2) ^ j
  have hn : Runs m C n := by unfold n; nc
  have hp : C.Poly n := IsPoly.base _
  have hmag (a) : C.mag j a ≤ Real.exp (n a : ℝ) :=
    (pow_le_pow_left₀ (by est : (0:ℝ) ≤ 2)
      (by est [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) (n a)).trans_eq (exp_nat _).symm
  have hb : ∀ᶠ a in C.l, x a ≤ n a :=
    hi.mono fun a ha => Real.exp_le_exp.mp
      (ha.trans ((C.mag_mono (le_max_left i k) a).trans (hmag a)))
  let y a := Max.max (x a) (-(n a : ℝ))
  have hy : RunsR m C y := by unfold y; nc
  refine ⟨fun a => Real.exp (y a), ?_, ?_⟩
  · have he := exp_poly hn hp hy.ofReal (hb.mono fun a ha => by
      rw [Complex.norm_real]
      est +zeta [ha])
    exact he.re
  · exact Eventually.of_forall fun a => by
      show dist (Real.exp (x a)) (Real.exp (Max.max (x a) (-(n a : ℝ)))) ≤ _
      have hs : Real.exp (-(n a : ℝ)) ≤ C.eps k a :=
        (Real.exp_neg _).trans_le
          ((inv_anti₀ (C.mag_pos j a) (hmag a)).trans (C.eps_anti (le_max_right i k) a))
      rw [Real.exp_monotone.map_max]
      est [hs, Real.exp_pos (x a), C.eps_pos k a]

@[nc 1100] theorem exp_const {c : ℝ} (hc : RunsR m C (fun _ => c)) :
    RunsR m C (fun _ => Real.exp c) :=
  hc.exp (.const _)

end RunsR

/-! ## Scaling for log -/

-- Successive levels u and v are at least 1 and v/u ∈ [1/2,1].
private theorem log_step (hx : RunsR m C x) :
    RunsR m C (fun a => Real.log (max (x a) 1) - Real.log (max (x a * 2⁻¹) 1)) := by
  let u a := max (x a) 1
  let v a := max (x a * 2⁻¹) 1
  have hu (a) : 1 ≤ u a := le_max_right ..
  have hv (a) : 1 ≤ v a := le_max_right ..
  have hg : Guarded C (fun a => ‖u a‖) :=
    (Guarded.const zero_lt_one).mono
      (Eventually.of_forall fun a => (hu a).trans (le_abs_self _))
  have hr : RunsR m C (fun a => v a / u a) :=
    .div (by unfold v; nc) (by unfold u; nc) hg
  have he := hr.ofReal.log_disk (Eventually.of_forall fun a => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    est +zeta)
  refine he.re.neg.congr (Eventually.of_forall fun a => ?_)
  have hu' := zero_lt_one.trans_le (hu a)
  have hv' := zero_lt_one.trans_le (hv a)
  change - (Complex.log ((v a / u a : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_log (div_pos hv' hu').le, Complex.ofReal_re,
    Real.log_div hv'.ne' hu'.ne', neg_sub]

-- Telescope until the last log is log 1; a polynomial number of
-- halvings suffices since x has a moderate upper bound.
private theorem log_max (hx : RunsR m C x) :
    RunsR m C (fun a => Real.log (max (x a) 1)) := by
  obtain ⟨k, hk⟩ := hx.upper
  let n a := (C.n a + 2) ^ k
  have hp : C.Poly n := IsPoly.base _
  let f a (i : ℕ) := Real.log (max (x a * (2⁻¹) ^ i) 1)
  have hs : RunsR m C (fun a => ∑ i ∈ Finset.range (n a), (f a i - f a (i+1))) := by
    refine .sum_range (by unfold n; nc) hp ?_
    intro _ D p he i hi hil
    have hip : D.Poly i := (he.poly hp).mono (hil.mono fun _ => Nat.le_of_lt)
    simp only [f, pow_succ, ← mul_assoc]
    exact log_step (by nc)
  refine hs.congr (hk.mono fun a ha => ?_)
  have he : x a * (2⁻¹) ^ (n a) ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (C.mag_pos k a)).mpr ha
  dsimp only
  rw [Finset.sum_range_sub']
  simp only [f, pow_zero, mul_one, max_eq_right he, Real.log_one, sub_zero]

private theorem log_split {t : ℝ} (ht : 0 < t) :
    Real.log (max t 1) - Real.log (max t⁻¹ 1) = Real.log t := by
  rcases le_total 1 t with h | h
  · rw [max_eq_left h, max_eq_right (inv_le_one_of_one_le₀ h), Real.log_one, sub_zero]
  · rw [max_eq_right h, max_eq_left ((one_le_inv₀ ht).mpr h),
      Real.log_one, Real.log_inv, sub_neg_eq_add, zero_add]

theorem Guarded.norm (hg : Guarded C x) : Guarded C (fun a => ‖x a‖) :=
  hg.mono (Eventually.of_forall fun _ => le_abs_self _)

namespace RunsR

theorem log_pos (hx : RunsR m C x) (hg : Guarded C x) :
    RunsR m C (fun a => Real.log (x a)) :=
  ((log_max hx).sub (log_max (hx.inv hg.norm))).congr (hg.pos.mono fun _ => log_split)

@[nc] theorem log (hx : RunsR m C x) (hg : Guarded C (fun a => |x a|)) :
    RunsR m C (fun a => Real.log (x a)) :=
  (hx.abs.log_pos hg).congr (Eventually.of_forall fun _ => Real.log_abs _)

@[nc 1100] theorem log_const {c : ℝ} (hc : RunsR m C (fun _ => c)) :
    RunsR m C (fun _ => Real.log c) := by
  by_cases h : c = 0
  · rw [h, Real.log_zero]
    exact zero
  exact hc.log (.const (abs_pos.mpr h))

end RunsR

/-! ## Powers and sqrt -/

theorem Moderate.rpow_poly (hx : Moderate C x) (hg : Guarded C x)
    {n : α → ℕ} (hp : C.Poly n) (hb : ∀ᶠ a in C.l, |y a| ≤ n a) :
    Moderate C (fun a => x a ^ y a) := by
  have h₁ := hx.pow hp (hg.pos.mono fun _ h => h.le)
  have h₂ := hg.moderate_inv.pow hp (hg.pos.mono fun _ h => (inv_pos.mpr h).le)
  refine (h₁.max h₂).mono ((hb.and hg.pos).mono ?_)
  rintro a ⟨h, ha⟩
  rcases le_total 1 (x a) with h₀ | h₀
  · exact le_sup_of_le_left
      ((Real.rpow_le_rpow_of_exponent_le h₀ (le_of_abs_le h)).trans_eq (Real.rpow_natCast ..))
  · apply le_sup_of_le_right
    simpa only [Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow] using
      Real.rpow_le_rpow_of_exponent_ge ha h₀ (neg_le_of_abs_le h)

theorem Moderate.rpow_const (hx : Moderate C x) (hg : Guarded C x) (y : ℝ) :
    Moderate C (fun a => x a ^ y) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |y|
  exact hx.rpow_poly hg (IsPoly.const n) (Eventually.of_forall fun _ => hn.le)

theorem Guarded.rpow_const (hg : Guarded C x) (hx : Moderate C x) (y : ℝ) :
    Guarded C (fun a => x a ^ y) :=
  .of_inv (hg.pos.mono fun _ h => Real.rpow_pos_of_pos h _)
    ((hx.rpow_const hg (-y)).congr (hg.pos.mono fun _ h => Real.rpow_neg h.le y))

namespace RunsR

@[nc] theorem rpow (hx : RunsR m C x) (hy : RunsR m C y)
    (hg : Guarded C x) (hm : Moderate C (fun a => x a ^ y a)) :
    RunsR m C (fun a => x a ^ y a) := by
  have he : (fun a => x a ^ y a) =ᶠ[C.l] (fun a => Real.exp (Real.log (x a) * y a)) :=
    hg.pos.mono fun _ h => Real.rpow_def_of_pos h _
  exact (((hx.log_pos hg).mul hy).exp (hm.congr he)).congr he.symm

@[nc 1100] theorem rpow_const (hx : RunsR m C x) (hg : Guarded C x)
    {y : ℝ} (hy : RunsR m C (fun _ => y)) :
    RunsR m C (fun a => x a ^ y) :=
  hx.rpow hy hg (hx.upper.rpow_const hg y)

/-- Evaluate real square root (no guard). -/
@[nc] theorem sqrt (hx : RunsR m C x) : RunsR m C (fun a => √(x a)) := by
  refine of_approx fun k => ⟨fun a => √(Max.max (x a) (C.eps k a ^ 2)), ?_, ?_⟩
  · simp only [Real.sqrt_eq_rpow]
    apply rpow_const (by nc) _ (by nc)
    simp only [sq]
    exact ((Guarded.eps k).mul (Guarded.eps k)).mono
      (Eventually.of_forall fun _ => le_max_right ..)
  · exact Eventually.of_forall fun a => by
      dsimp only
      rw [Real.sqrt_monotone.map_max, Real.sqrt_sq (C.eps_pos ..).le]
      est [C.eps_pos k a]

@[nc low] theorem norm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Coord V] [NCInner V] {v : α → V} (hv : RunsR m C v) :
    RunsR m C (fun a => ‖v a‖) :=
  hv.norm_sq.sqrt.congr (Eventually.of_forall fun _ => Real.sqrt_sq (norm_nonneg _))

end RunsR

/-! ## Inverse trigonometric functions; π -/

-- To recover the angle t ∈ [-π/2, π/2], note (1 + exp(it))/2
-- has argument t/2 and is close enough to 1 to use the log series.

private noncomputable def chord (t : ℝ) : ℂ :=
  ⟨(1 + Real.cos t) / 2, Real.sin t / 2⟩

private theorem norm_chord {t : ℝ} (ht : t ∈ Set.Icc (-(π/2)) (π/2)) :
    ‖chord t - 1‖ ≤ 3/4 := by
  have h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le ht.1 ht.2
  apply le_of_sq_le_sq _ (by est)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [chord, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  est [h, Real.sin_sq_add_cos_sq t]

private theorem chord_two_mul (t : ℝ) :
    chord (2 * t) = (Real.cos t : ℂ) * Complex.exp (t * Complex.I) := by
  apply Complex.ext <;>
    simp only [chord, Complex.mul_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
      Real.sin_two_mul, Real.cos_two_mul] <;>
    est

private theorem log_chord {t : ℝ} (ht : t ∈ Set.Icc (-(π/2)) (π/2)) :
    (Complex.log (chord t)).im = t / 2 := by
  have hc : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by est [Real.pi_pos, ht.1], by est [Real.pi_pos, ht.2]⟩
  have h := chord_two_mul (t / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  rw [h, Complex.log_im, Complex.arg_real_mul _ hc, Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨by est [Real.pi_pos, ht.1], by est [Real.pi_pos, ht.2]⟩

private theorem sin_arcsin (x : ℝ) : Real.sin (Real.arcsin x) = max (-1) (min 1 x) := by
  rcases le_total 1 x with h | h
  · rw [Real.arcsin_of_one_le h, Real.sin_pi_div_two, min_eq_left h, max_eq_right (by est)]
  rw [min_eq_right h]
  rcases le_total (-1) x with h' | h'
  · rw [max_eq_right h', Real.sin_arcsin h' h]
  · rw [max_eq_left h', Real.arcsin_of_le_neg_one h', Real.sin_neg, Real.sin_pi_div_two]

namespace RunsR

@[nc] theorem arcsin (hx : RunsR m C x) : RunsR m C (fun a => Real.arcsin (x a)) := by
  have hc : RunsR m C (fun a => chord (Real.arcsin (x a))) := by
    simp only [chord, Real.cos_arcsin, sin_arcsin]
    nc
  have hl := hc.log_disk (Eventually.of_forall fun _ => norm_chord (Real.arcsin_mem_Icc _))
  exact ((ofNat 2).mul hl.im).congr (Eventually.of_forall fun a =>
    (congrArg (2 * ·) (log_chord (Real.arcsin_mem_Icc (x a)))).trans (mul_div_cancel₀ _ two_ne_zero))

@[nc] theorem real_pi : RunsR m C (fun _ => π) := by
  rw [show π = 2 * Real.arcsin 1 by rw [Real.arcsin_one, mul_div_cancel₀ _ two_ne_zero]]
  nc

@[nc] theorem arccos (hx : RunsR m C x) : RunsR m C (fun a => Real.arccos (x a)) := by
  simp only [Real.arccos_eq_pi_div_two_sub_arcsin]
  nc

@[nc] theorem arctan (hx : RunsR m C x) : RunsR m C (fun a => Real.arctan (x a)) := by
  simp only [Real.arctan_eq_arcsin]
  exact (hx.div (by nc) ((Guarded.const zero_lt_one).mono
    (Eventually.of_forall fun a => by est [sq_nonneg (x a)]))).arcsin

/-! ## Phase reduction and trigonometric functions -/

@[nc 1100] theorem cexp_I (hx : RunsR m C x) :
    RunsR m C (fun a => Complex.exp (x a * Complex.I)) := by
  obtain ⟨i, hi, he⟩ := (hx.div_const (t := 2*π) (by nc)).intNear
  have hy : RunsR m C (fun a => ((x a - i a * (2*π) : ℝ) : ℂ) * Complex.I) := by nc
  obtain ⟨n, hn⟩ := exists_nat_gt (2*π)
  have h := exp_poly (by nc) (IsPoly.const n) hy (he.mono fun a ha => by
    rw [norm_mul, Complex.norm_I, Complex.norm_real]
    est [ha, hn, Real.pi_pos])
  refine h.congr (Eventually.of_forall fun a => ?_)
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_ofNat]
  rw [sub_mul, Complex.exp_sub, mul_assoc (i a : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, div_one]

@[nc] theorem sin (hx : RunsR m C x) : RunsR m C (fun a => Real.sin (x a)) :=
  hx.cexp_I.im.congr (Eventually.of_forall fun _ => Complex.exp_ofReal_mul_I_im _)

@[nc] theorem cos (hx : RunsR m C x) : RunsR m C (fun a => Real.cos (x a)) :=
  hx.cexp_I.re.congr (Eventually.of_forall fun _ => Complex.exp_ofReal_mul_I_re _)

@[nc] theorem cexp (hz : RunsR m C z)
    (hb : Moderate C (fun a => Real.exp (z a).re)) :
    RunsR m C (fun a => Complex.exp (z a)) := by
  refine ((hz.re.exp hb).ofReal.mul hz.im.cexp_I).congr (Eventually.of_forall fun a => ?_)
  simp only [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

@[nc 1200] theorem cexp_const {c : ℂ} (hc : RunsR m C (fun _ => c)) :
    RunsR m C (fun _ => Complex.exp c) :=
  hc.cexp (.const _)

@[nc 1200] theorem rpow_const_const {c d : ℝ}
    (hc : RunsR m C (fun _ => c)) (hd : RunsR m C (fun _ => d)) :
    RunsR m C (fun _ => c ^ d) := by
  rcases lt_trichotomy 0 c with h | h | h
  · exact hc.rpow_const (.const h) hd
  · rw [← h]
    by_cases hz : d = 0
    · rw [hz, Real.rpow_zero]; exact one
    · rw [Real.zero_rpow hz]; exact zero
  · rw [Real.rpow_def_of_neg h]
    nc

@[nc] theorem tan (hx : RunsR m C x) (hg : Guarded C (fun a => |Real.cos (x a)|)) :
    RunsR m C (fun a => Real.tan (x a)) := by
  simp only [Real.tan_eq_sin_div_cos]
  exact hx.sin.div hx.cos hg

@[nc 1100] theorem tan_const {c : ℝ} (hc : RunsR m C (fun _ => c)) :
    RunsR m C (fun _ => Real.tan c) := by
  rw [Real.tan_eq_sin_div_cos]
  exact hc.sin.div_const hc.cos

private theorem exp_both (hx : RunsR m C x) (hb : Moderate C (fun a => Real.exp |x a|)) :
    RunsR m C (fun a => Real.exp (x a)) ∧ RunsR m C (fun a => Real.exp (-x a)) :=
  ⟨hx.exp (hb.mono (Eventually.of_forall fun _ => Real.exp_le_exp.mpr (le_abs_self _))),
    hx.neg.exp (hb.mono (Eventually.of_forall fun _ => Real.exp_le_exp.mpr (neg_le_abs _)))⟩

@[nc] theorem sinh (hx : RunsR m C x) (hb : Moderate C (fun a => Real.exp |x a|)) :
    RunsR m C (fun a => Real.sinh (x a)) := by
  simp only [Real.sinh_eq]
  obtain ⟨h, h'⟩ := hx.exp_both hb
  exact (h.sub h').div_const (ofNat 2)

@[nc] theorem cosh (hx : RunsR m C x) (hb : Moderate C (fun a => Real.exp |x a|)) :
    RunsR m C (fun a => Real.cosh (x a)) := by
  simp only [Real.cosh_eq]
  obtain ⟨h, h'⟩ := hx.exp_both hb
  exact (h.add h').div_const (ofNat 2)

@[nc 1100] theorem sinh_const {c : ℝ} (hc : RunsR m C (fun _ => c)) :
    RunsR m C (fun _ => Real.sinh c) :=
  hc.sinh (.const _)

@[nc 1100] theorem cosh_const {c : ℝ} (hc : RunsR m C (fun _ => c)) :
    RunsR m C (fun _ => Real.cosh c) :=
  hc.cosh (.const _)

@[nc] theorem arsinh (hx : RunsR m C x) : RunsR m C (fun a => Real.arsinh (x a)) := by
  have he {f : α → ℝ} (hf : RunsR m C f) :
      RunsR m C (fun a => Real.exp (Real.arsinh (f a))) := by
    simp only [Real.exp_arsinh]; nc only [hf]
  have hi : Moderate C (fun a => (Real.exp (Real.arsinh (x a)))⁻¹) := by
    simpa only [Real.arsinh_neg, Real.exp_neg] using (he hx.neg).upper
  have h := (he hx).log_pos (.of_inv (Eventually.of_forall fun _ => Real.exp_pos _) hi)
  simpa only [Real.log_exp] using h

end RunsR

/-! ## Analytic NC germs -/

namespace NCAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable {p : E} {f g : E → ℝ} {w : E → ℂ}

@[nc] theorem exp (hf : NCAt f p) : NCAt (fun t => Real.exp (f t)) p :=
  of_runsR hf.analyticAt.rexp fun _ _ _ hx ht =>
    (hf.runsR_nc hx ht).exp (.of_tendsto (hf.continuousAt.tendsto.comp ht).rexp)

@[nc] theorem cexp (hw : NCAt w p) : NCAt (fun t => Complex.exp (w t)) p :=
  of_runsR (Complex.contDiff_exp.contDiffAt.analyticAt.fun_comp hw.analyticAt)
    fun _ _ _ hx ht =>
      (hw.runsR_nc hx ht).cexp (.of_tendsto (hw.re.continuousAt.tendsto.comp ht).rexp)

@[nc] theorem log (hf : NCAt f p) (hne : f p ≠ 0) :
    NCAt (fun t => Real.log (f t)) p :=
  of_runsR ((Real.contDiffAt_log.mpr hne).analyticAt.fun_comp hf.analyticAt)
    fun _ _ _ hx ht => (hf.runsR_nc hx ht).log
      (.of_tendsto (abs_pos.mpr hne) (hf.continuousAt.tendsto.comp ht).abs)

@[nc 1100] theorem log_const {c : ℝ} (hc : NCAt (fun _ => c) p) :
    NCAt (fun _ => Real.log c) p :=
  hc.unary analyticAt_const RunsR.log_const

@[nc] theorem sin (hf : NCAt f p) : NCAt (fun t => Real.sin (f t)) p :=
  hf.unary (Real.contDiff_sin.contDiffAt.analyticAt.fun_comp hf.analyticAt) RunsR.sin

@[nc] theorem cos (hf : NCAt f p) : NCAt (fun t => Real.cos (f t)) p :=
  hf.unary (Real.contDiff_cos.contDiffAt.analyticAt.fun_comp hf.analyticAt) RunsR.cos

@[nc] theorem tan (hf : NCAt f p) (hne : Real.cos (f p) ≠ 0) :
    NCAt (fun t => Real.tan (f t)) p := by
  simp only [Real.tan_eq_sin_div_cos]
  exact hf.sin.div hf.cos hne

@[nc 1100] theorem tan_const {c : ℝ} (hc : NCAt (fun _ => c) p) :
    NCAt (fun _ => Real.tan c) p :=
  hc.unary analyticAt_const RunsR.tan_const

@[nc] theorem sinh (hf : NCAt f p) : NCAt (fun t => Real.sinh (f t)) p := by
  simp only [Real.sinh_eq]
  nc

@[nc] theorem cosh (hf : NCAt f p) : NCAt (fun t => Real.cosh (f t)) p := by
  simp only [Real.cosh_eq]
  nc

@[nc] theorem sqrt (hf : NCAt f p) (hne : f p ≠ 0) :
    NCAt (fun t => √(f t)) p :=
  hf.unary (AnalyticAt.ngSqrt hf.analyticAt hne) RunsR.sqrt

@[nc 1100] theorem sqrt_const {c : ℝ} (hc : NCAt (fun _ => c) p) :
    NCAt (fun _ => √c) p :=
  hc.unary analyticAt_const RunsR.sqrt

@[nc] theorem rpow (hf : NCAt f p) (hg : NCAt g p) (hne : f p ≠ 0) :
    NCAt (fun t => f t ^ g t) p := by
  have h := ((hf.log hne).mul hg).exp
  rcases hne.lt_or_gt with h₀ | h₀
  · have hm : NCAt (fun t => Real.cos (g t * π)) p := by nc
    exact (h.mul hm).congr ((hf.continuousAt.eventually (gt_mem_nhds h₀)).mono
      fun _ hx => (Real.rpow_def_of_neg hx _).symm)
  · exact h.congr ((hf.continuousAt.eventually (lt_mem_nhds h₀)).mono
      fun _ hx => (Real.rpow_def_of_pos hx _).symm)

@[nc 1100] theorem rpow_const_const {c d : ℝ}
    (hc : NCAt (fun _ => c) p) (hd : NCAt (fun _ => d) p) :
    NCAt (fun _ => c ^ d) p :=
  hc.binary hd analyticAt_const RunsR.rpow_const_const

@[nc] theorem arctan (hf : NCAt f p) : NCAt (fun t => Real.arctan (f t)) p :=
  hf.unary (Real.contDiff_arctan.contDiffAt.analyticAt.fun_comp hf.analyticAt) RunsR.arctan

@[nc] theorem arsinh (hf : NCAt f p) : NCAt (fun t => Real.arsinh (f t)) p :=
  hf.unary (Real.analyticAt_arsinh.fun_comp hf.analyticAt) RunsR.arsinh

@[nc] theorem arcsin (hf : NCAt f p) (h₁ : f p ≠ -1) (h₂ : f p ≠ 1) :
    NCAt (fun t => Real.arcsin (f t)) p :=
  hf.unary ((Real.contDiffAt_arcsin h₁ h₂).analyticAt.fun_comp hf.analyticAt) RunsR.arcsin

@[nc] theorem arccos (hf : NCAt f p) (h₁ : f p ≠ -1) (h₂ : f p ≠ 1) :
    NCAt (fun t => Real.arccos (f t)) p :=
  hf.unary ((Real.contDiffAt_arccos h₁ h₂).analyticAt.fun_comp hf.analyticAt) RunsR.arccos

@[nc 1100] theorem arcsin_const {c : ℝ} (hc : NCAt (fun _ => c) p) :
    NCAt (fun _ => Real.arcsin c) p :=
  hc.unary analyticAt_const RunsR.arcsin

@[nc 1100] theorem arccos_const {c : ℝ} (hc : NCAt (fun _ => c) p) :
    NCAt (fun _ => Real.arccos c) p :=
  hc.unary analyticAt_const RunsR.arccos

@[nc] theorem csin (hw : NCAt w p) : NCAt (fun t => Complex.sin (w t)) p := by
  unfold Complex.sin; nc

@[nc] theorem ccos (hw : NCAt w p) : NCAt (fun t => Complex.cos (w t)) p := by
  unfold Complex.cos; nc

@[nc] theorem csinh (hw : NCAt w p) : NCAt (fun t => Complex.sinh (w t)) p := by
  unfold Complex.sinh; nc

@[nc] theorem ccosh (hw : NCAt w p) : NCAt (fun t => Complex.cosh (w t)) p := by
  unfold Complex.cosh; nc

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Coord V] [NCInner V]

@[nc] theorem norm {v : E → V} (hv : NCAt v p) (hne : v p ≠ 0) :
    NCAt (fun t => ‖v t‖) p :=
  hv.unary (AnalyticAt.ngNorm hv.analyticAt hne) RunsR.norm

@[nc 1100] theorem norm_const {c : V} (hc : NCAt (fun _ => c) p) :
    NCAt (fun _ => ‖c‖) p :=
  hc.unary analyticAt_const RunsR.norm

end NCAt
end OAI.MathematicalPhysics.NewtonianGravity.NC
