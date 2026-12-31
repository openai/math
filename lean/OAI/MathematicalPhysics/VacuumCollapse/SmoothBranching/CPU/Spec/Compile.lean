module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.SpecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.CoreExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Melody
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Exec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.InkExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeWireExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.DualRat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Computing instructions and spectral kernels

Finishing the compiler (Co4, Vb, Ve, Vn): execution of the decoder
coefficients, using the printer closure properties including numerical
differentiation and quadrature.

* `makeCoreExec`: provider for `CoreExecAPI`. A general mask-kernel
  formula. We also handle the window kernels.
* `Execute.cabinetExec`: provider for `CabinetExec`, so **the
  instruction itself** is executable in low precision on compact
  chart ranges. In combination these allow us to feed the coefficients
  into the decoder (and the Write program, e.g. for precomputation
  on test signals).

Both results are in terms of *exact* instructions and kernels.
Thus, as usual with Comp, we can use analytic facts about the exact
objects, not having to estimate accumulated errors of nested
approximate calls ourselves.

The most interesting issue here is simulating a very large number of
passes, including high frequency powers and high differentiation
orders from Wide expansions. These powers need not be standard at the
precision level and naïve induction or iteration of first-order
differentiation doesn't apply. We exploit the algebraic normal form
(`NF.Stencil`), a high-order finite difference lemma (`Exec.FD`),
and the two-chart algebra. Only the atomic inputs need to be
differentiated, even though we are executing mask coefficients
that may involve differentiations of many nested operations.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll Ultra.Grow

section

open Ultra Param Feas MeasureTheory
open Micro (cis)

namespace Compile

/-! ## Certified quadrature, with integrable quadratic falloff -/

private lemma tail {f : Spec1} (hf : Integrable f) {C : ℝ} (hc : 0 < C)
    (b : ∀ t, ‖f t‖ * |t| ^ 2 ≤ C) {R : ℝ} (hr : 0 < R) :
    ‖(∫ t, f t) - ∫ t in -R..R, f t‖ ≤
      (4*C*(∫ t : ℝ, ((1+|t|)^2)⁻¹)) * R⁻¹ := by
  let g (t : ℝ) := ((1+|t|)^2)⁻¹
  rw [intervalIntegral.integral_of_le (neg_le_self hr.le),
    ← integral_add_compl measurableSet_Ioc hf, add_sub_cancel_left]
  rw [← integral_indicator measurableSet_Ioc.compl]
  have e : Integrable (fun t => 4*C/R^2 * g (t/R)) :=
    (integrable_weight.comp_div hr.ne').const_mul _
  refine le_trans (norm_integral_le_of_norm_le e (.of_forall fun t => ?_)) ?_
  · by_cases w : t ∈ Set.Ioc (-R) R
    · rw [Set.indicator_of_notMem (by simpa using w), norm_zero]
      unfold g
      positivity
    · rw [Set.indicator_of_mem w]
      have h : R ≤ |t| := le_of_not_gt fun j => w
        ⟨(abs_lt.mp j).1, (abs_lt.mp j).2.le⟩
      unfold g
      rw [abs_div, abs_of_pos hr]
      field_simp
      calc
        _ ≤ ‖f t‖ * (2 * |t|)^2 := by gcongr; linarith
        _ ≤ _ := by linarith [b t]
  · rw [integral_const_mul, Measure.integral_comp_div g, abs_of_pos hr, smul_eq_mul]
    dsimp [g]
    field_simp; exact le_rfl

private lemma quadrature {P : Plan} {W : Work} {f : Var Spec1}
    (hf : Here W (Integrable f))
    (jet : ∀ [Point], Active W → ∀ t : Hy ℝ, JetAt P.poly 1 1 f t)
    (decay : ∀ [Point], Active W → ∀ t : Hy ℝ, ‖f t‖ * |t|^2 ≲[P.poly] 1)
    (eval : ∀ ⦃U⦄, U ⊒[P] W → ∀ t : Var ℝ, Comp P U t → Comp P U (f t)) :
    Comp P W (∫ t, f t) := by
  refine Comp.lim (fun n => let R := (P.base : ℝ)^n; ∫ t in -R..R, f t) ?_ ?_
  · exact fun n s => Comp.intervalIntegral_jet (Comp.base_pow s).neg (Comp.base_pow s) f
      (fun a t _ => jet a t) (fun _ r t h _ => eval r t h)
  intro n _ s _ a
  obtain ⟨C, hc, hp, h⟩ := P.poly.uniform (fun _ => True)
    (fun t => ‖f t‖ * |t|^2) (fun _ => 1) (fun t _ => decay a t)
  let D := ∫ t : ℝ, ((1+|t|)^2)⁻¹
  have w : Ev (‖(∫ t, f t) - (∫ t in -((P.base : ℝ)^n)..(P.base : ℝ)^n, f t)‖ ≤
      4*C*D * P.step n) :=
    filter_all _ => tail ¡(hf.ev a) ¡hp
      (fun t => (le_abs_self _).trans (by simpa only [abs_one,mul_one] using (¡h) t trivial))
      (pow_pos (Nat.cast_pos.mpr ¡P.base_pos.ev) _)
  ugrow [w, P.poly.bound_one.mpr hc, P.neglig_step s]

/-! ## Computing on both charts

Extension from the compact charts uses one decision with a large
overlap; no sharp decisions on approximate values.
-/

lemma reverse {k : ℕ} {m : Mask} (h : Fit k m) : Fit k m.swap := by
  refine ⟨h.smooth_out, h.smooth, fun v e => ?_⟩
  change m.2 v = _ * m.1 _
  rw [h.match_eq _ (inv_ne_zero e), inv_inv, ← mul_assoc, Complex.ofReal_inv, ← mul_pow,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr e), one_pow, one_mul]

variable [Session] {p : Precision} {W : Work}

private lemma overlap {t : Var ℝ} (ht : Comp (plan p) W t) {z : Var ℂ}
    (lo : ∀ ⦃U⦄, U ⊒[model] W → Here U (|t| ≤ 2) → Comp (plan p) U z)
    (hi : ∀ ⦃U⦄, U ⊒[model] W → Here U (1 ≤ |t|) → Comp (plan p) U z) :
    Comp (plan p) W z :=
  (ht.abs.sub Comp.one).soft_branch
    (lo (.cut _) (here_all by linarith [¿(here_cut _)]))
    (hi (.cut _) (here_all by linarith [¿(here_cut _)]))

variable {k : Hy ℕ} {m : Var Mask} {t : Var ℝ}

lemma littlePower (s : Std YY k) (c : Comp (plan p) W t) (small : Here W (|t| ≤ 2)) :
    Comp (plan p) W ((t : ℂ)^k) := by
  refine c.ofReal.pow_stage (s.mono YY_le_TicketLvl) (fun a => ?_)
  rw [Budget.bound_one]
  refine p.sub_le (sub.down ?_ (show sub.ok (2^k) from
    (s.map fun n => (2:ℝ)^n).subpow_ok _))
  exact filter_all _ => by
    rw [abs_of_nonneg (norm_nonneg _),norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ¡(small.ev a) k).trans (le_abs_self _)

lemma chart (h : MaskExec p W m) (fit : Here W (Fit k m)) (s : Std YY k)
    (c : Comp (plan p) W t) :
    Comp (plan p) W (m.1 t) := by
  refine overlap c (fun _ r b => (h r t (c.mono r) b).1) ?_
  intro U r b
  have i := (c.mono r).inv (fun a => by ugrow [b.ev a])
  have e : Here U (|t⁻¹| ≤ 2) := here_all by
    dsimp only
    rw [abs_inv]; exact (inv_le_one_of_one_le₀ ¿b).trans (by norm_num)
  exact ((littlePower s i e).mul_complex (h r _ i e).2).congr (here_all
    (¿(fit.mono r)).match_eq _ (abs_pos.mp (one_pos.trans_le ¿b)) |>.symm)

lemma shutter (c : Comp (plan p) W t) : Comp (plan p) W (win t) :=
  (Comp.ofNat.sub (c.pow 2)).smoothTransition.ofReal

lemma shutter_power (s : Std YY k) (c : Comp (plan p) W t) :
    Comp (plan p) W (moment k t) := by
  let x : Var ℝ := max (-2) (min 2 t)
  have d : Comp (plan p) W x := Comp.ofNat.neg.max (Comp.ofNat.min c)
  refine ((littlePower s d ?_).mul_complex (shutter c)).congr (here_all ?_)
  · exact here_all abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  · dsimp only [moment,x]
    by_cases h : 2 ≤ |t|
    · rw [win_zero h, mul_zero, mul_zero]
    obtain ⟨a,b⟩ := abs_le.mp (not_le.mp h).le
    rw [min_eq_right b, max_eq_right a]

/-! ## Quadrature of the Fourier integral -/

omit [Session] in
private lemma unit (x : ℝ) : ‖cis x‖ = 1 := by simp [cis, Complex.norm_exp]

omit [Session] in
private lemma slope (v u : ℝ) (j : ℕ) (h : j ≤ 1) :
    ‖iteratedFDeriv ℝ j (fun u => cis (-(v*u))) u‖ ≤ max 1 |v| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have d := (((hasDerivAt_id' u).const_mul v).neg.ofReal_comp.const_mul Complex.I).cexp.deriv
  simp only [Pi.neg_apply] at d
  interval_cases j
  · rw [iteratedDeriv_zero,unit]; exact le_max_left ..
  · unfold cis; rw [iteratedDeriv_one,d]
    simp [Complex.norm_exp]

private lemma phase [Point] {t : Hy ℝ} (h : t ≲[(plan p).poly] 1) (u : Hy ℝ) :
    JetAt (plan p).poly 1 1 (fun u => cis (-(t*u))) u := by
  have s (v : ℝ) : ContDiff ℝ 1 (fun u => cis (-(v*u))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).neg))).cexp
  refine .of_iter (.of_forall (s t).contDiffAt) (fun j e => ?_)
  have b := e.mono (slope t u j)
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) b).trans (.max (.refl _) h.abs)

variable [SpecTheory]

private lemma shellJet [Point] (p : Precision) {m : Hy Mask} (g : Shell k 0 m)
    (s : Std YY k) {j : Hy ℕ} (sj : Std YY j) (u : Hy ℝ) :
    JetAt (plan p).poly j 1 m.1 u := by
  have : Fact Scale.Ok := ⟨session_ok⟩
  refine .of_iter (g.fit.mono fun w => (w.smooth.of_le ?_).contDiffAt) (fun i e => ?_)
  · exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have b := (g.deriv_weight s (sj.of_le e) u).mono p.sub_le
  simp only [Real.rpow_zero] at b
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_max_left ..))))) b

lemma kernel (sample : ∀ ⦃U⦄, U ⊒[model] W → ∀ v : Var ℝ, Comp (plan p) U v →
      Comp (plan p) U (m.1 v))
    (good : ∀ [Point], Active W → Shell k 0 m) (s : Std YY k) (h : Ev (2 ≤ k))
    (c : Comp (plan p) W t) :
    Comp (plan p) W (core m.1 t) := by
  have i : Here W (Integrable m.1) := .of fun a =>
    filter_all _ => (¡(good a).fit).integrable ¡h
  have n : Comp (plan p) W ((2*Real.pi)⁻¹) :=
    (Comp.ofNat.mul Comp.real_pi).inv fun _ =>
      .of_le (.of_forall zero_le_one) (.of_forall (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi]))
  refine (n.ofReal.mul_complex (quadrature (f := fun u => cis (-(t*u))*m.1 u)
    ?_ ?_ ?_ ?_)).congr (here_all by
      dsimp only
      simp [core,proj_apply 1 ¿i])
  · exact here_all (¿i).bdd_mul
      (Continuous.aestronglyMeasurable (by unfold cis; fun_prop))
      (.of_forall fun _ => (unit _).le)
  · intro _ a u
    simpa only [mul_one] using (phase (c.bound a) u).mul
      (shellJet p (good a) s (.const 1) u) (.const 1)
  · intro _ a u
    have : Fact Scale.Ok := ⟨session_ok⟩
    have b := ((good a).weight s u).mono p.sub_le
    simp only [Real.rpow_zero] at b
    simp only [norm_mul,unit,one_mul]
    refine .trans (.of_le (.of_forall (mul_nonneg (norm_nonneg _) (sq_nonneg _))) ?_) b
    exact h.mono fun hk => mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) 2).trans
        (pow_le_pow_right₀ (le_max_left ..) hk)) (norm_nonneg _)
  · intro U r u d
    refine (((c.mono r).mul d).neg.exp_I.congr (y := cis (-(t*u))) ?_).mul_complex (sample r u d)
    exact here_all congrArg Complex.exp (mul_comm ..)

/-! ## Computing mask jets -/

lemma deriv (h : MaskExec p W m) (good : ∀ [Point], Active W → Shell k 0 m)
    (s : Std YY k) {j : Hy ℕ} (sj : Std YY j) (c : Comp (plan p) W t) :
    Comp (plan p) W (iteratedDeriv j m.1 t) ∧
      Comp (plan p) W (iteratedDeriv j m.2 t) := by
  have d {f : Var Mask} (e : MaskExec p W f) (g : ∀ [Point], Active W → Shell k 0 f) :=
    Comp.iteratedDeriv (P := plan p) (W := W) (x := t) f.1 (sj.mono YY_le_TicketLvl)
      (fun a _ _ => shellJet p (g a) s (sj.map (2*·)) _)
      (fun _ b _ => chart e (.of fun a => (g a).fit) s (c.add b))
  exact ⟨d h good, d (f := m.swap) (fun _ r _ b u => (h r _ b u).symm)
    (fun a => ⟨(good a).fit.mono reverse, (good a).right, (good a).left⟩)⟩

end Compile

lemma makeCoreExec [SpecTheory] : CoreExecAPI where
  mask := fun {_ _ _ _ _} hm good s h _ hv =>
    Compile.kernel (fun _ r _ => Compile.chart (fun _ t => hm (t.trans r))
      (.of fun a => (good (a.up r)).fit) s) good s h hv
  moment := fun {_ _ _ j} sj _ c =>
    Compile.kernel (m := momentMask 2 j)
      (fun _ _ _ => Compile.shutter_power sj)
      (fun _ => haveI : Fact Scale.Ok := ⟨session_ok⟩; Shell.momentMask (.const _) sj)
      (.const 2) (.of_forall le_rfl) c
  window := Compile.shutter

end

section
namespace NF

open Ultra Param Code Cal Feas Pattern EAlg

/-! ## Polynomial compiler

Test the polynomials for executability.
Crucially, though we have polynomials with YY-level (not merely
reader-level) many factors, the generators tested at a compactified
chart argument are all of nonnegative cost. This is what lets
the product algorithm through.
-/

namespace Execute
open scoped Ultra.UPar

variable [SmoothBranching.CPU.Session]

local notation "C" => Comp (plan Precision.low)
local notation "Mx" => MaskExec Precision.low
abbrev Pl := plan Precision.low

-- Evaluate probe on compact charts

structure Checks (W : Work) (d : Var Data) (v : Var ℝ) (f : Hy Probe) : Prop where
  eval : C W (f d v)
  bound [Point] : Active W → Near 0 (f d v) (f d v)

/-- Data for testing polynomial stencils. -/
structure Busy (W : Work) (p : Hy Pattern) (N : Hy ℕ) (d : Var Data) : Prop
    extends Ready p N where
  good [Point] : Active W → Compare p N 0 d d
  weight {n : Hy ℕ} : Ev (n ≤ N) →
    ∀ a : Tap, C W (weight d n a)
  gate {x : Hy Mono} {s : Hy Strike} : Ev (x ∈ p.xs) → Ev (s ∈ p.strikes) →
    ∀ i : SymIx, C W (d.gate x s i)
  coil {n : Hy ℕ} {x b : Hy Mono} {o : Hy Orders} : Ev (n ≤ N) →
    Ev (x ∈ p.xs) → Ev (b ∈ p.xs) → Ev (o ∈ p.coils) →
    ∀ i j : SymIx, C W (d.coil n x b o i j)
  layer {n : Hy ℕ} {x y : Hy Mono} {o : Hy Orders} : Ev (n < N) →
    Ev (x ∈ p.xs) → Ev (y ∈ p.xs) → Ev (o ∈ p.films) →
    Mx W (p.layer d n (x+y) o)

namespace Busy

variable {W : Work} {p : Hy Pattern} {N : Hy ℕ} {d : Var Data} {v : Var ℝ}

lemma test [SpecTheory] (h : Busy W p N d) (cv : C W v) (hv : Here W (|v| ≤ 2)) :
    Test (Checks W d v) p N := by
  let b [Point] (a : Active W) := (h.good a).test (hv.ev a)
  exact {
    arg := ⟨cv.ofReal, fun a => (b a).arg⟩
    weight hn t := ⟨h.weight hn t, fun a => (b a).weight hn t⟩
    gate hx hs i := ⟨h.gate hx hs i, fun a => (b a).gate hx hs i⟩
    coil hn hx hy ho i j := ⟨h.coil hn hx hy ho i j, fun a => (b a).coil hn hx hy ho i j⟩
    layer hn hx hy ho r _ sj := ⟨by
      have s := h.plan.map₂ (h.length.of_le (hn.mono le_of_lt)) (fun p n => p.skin n)
      have c := Compile.deriv (h.layer hn hx hy ho)
        (fun a => ((h.good a).layer hn hx hy ho).left) s sj cv
      cases r; exact c.1; exact c.2, fun a => (b a).layer hn hx hy ho r sj⟩
    congr c e := ⟨c.eval.congr (here_all by simp only [¡e]), fun a => (b a).congr (c.bound a) e⟩
    neg c := ⟨c.eval.neg, fun a => (b a).neg (c.bound a)⟩
    sum hn c := ⟨by
      simp only [Finset.sum_apply]
      exact Comp.sum_range_std (hn.mono YY_le_TicketLvl) (fun i e => (c i e).eval),
      fun a => (b a).sum hn (fun i e => (c i e).bound a)⟩
    prod hn c := ⟨by
      have hs := (hn.map Finset.range).map Finset.card
      simp only [Finset.prod_apply]
      refine Comp.prod_std _ (hs.mono YY_le_TicketLvl) _
        (fun i e => (c i (e.mono Finset.mem_range.mp)).eval) (fun a => ?_)
      refine Budget.Bound.mono ?_ Precision.low.sub_le
      refine prod_bound _ _ (sub_powers hs) (fun i e => ?_)
      exact .max (.refl _) (by simpa using ((c i (e.mono Finset.mem_range.mp)).bound a).left.bound),
      fun a => (b a).prod hn (fun i e => (c i e).bound a)⟩
  }

end Busy

/-! ## Scale settings -/

variable {W : Work}

structure Rate (W : Work) (x : Var ℝ) : Prop where
  val : C W x
  pos : Here W (0 < x)
  sep [Point] : Active W → 1 ≲[Pl.poly] x

/-- Rational scalar in the reader level (exponentiation will
preserve moderateness). -/
def Dial (r : Hy ℝ) : Prop :=
  Std ReaderLvl r ∧ Ev (∃ q : ℚ, (q : ℝ) = r)

namespace Rate

variable {x y : Var ℝ}

lemma same (h : Rate W x) [Point] (a : Active W) : x ≐[Pl.poly] 1 :=
  ⟨h.val.bound a, h.sep a⟩

lemma ratio (h : Rate W x) (g : Rate W y) : Rate W (x/y) :=
  ⟨h.val.div g.val g.sep, here_all div_pos ¿h.pos ¿g.pos,
    fun a => by ugrow [h.same a,g.same a]⟩

lemma pow (h : Rate W x) {r : Hy ℝ} (s : Dial r) : Rate W (x^r) := by
  have b [Point] (a : Active W) : x^r ≐[Pl.poly] 1 := by
    simpa only [Real.one_rpow] using
      (h.same a).rpow Pl.powers s.1 (h.pos.ev a) (.of_forall one_pos)
  exact ⟨h.val.rpow (Comp.rational_std (s.1.mono Pl.early.le) s.2)
    h.pos h.sep (fun a => (b a).1), here_all Real.rpow_pos_of_pos ¿h.pos r, fun a => (b a).2⟩

lemma number (h : Rate W x) : C W (Complex.ofReal x) := h.val.ofReal

lemma number_sep (h : Rate W x) [Point] (a : Active W) :
    1 ≲[Pl.poly] ‖(x : ℂ)‖ := by
  simp only [Complex.norm_real,Real.norm_eq_abs]
  ugrow [h.sep a]

lemma inv (h : Rate W x) : C W ((x : ℂ)⁻¹) :=
  h.number.inv_complex h.number_sep

lemma div (h : Rate W x) {z : Var ℂ} (c : C W z) : C W (z / (x : ℂ)) :=
  c.div_complex h.number h.number_sep

end Rate

namespace Dial
omit [SmoothBranching.CPU.Session]

variable {x y : Hy ℝ}

lemma natural {n : Hy ℕ} (h : Std ReaderLvl n) : Dial n :=
  ⟨h.map _, .of_forall ⟨n, Rat.cast_natCast _⟩⟩

lemma one : Dial 1 := ⟨.const _, .of_forall ⟨1, Rat.cast_one⟩⟩

lemma num {n : ℕ} [n.AtLeastTwo] : Dial (OfNat.ofNat n) :=
  natural (.const n)

lemma inv (h : Dial x) : Dial x⁻¹ :=
  ⟨h.1.map _, h.2.mono fun ⟨q,e⟩ => ⟨q⁻¹, by simp only [Rat.cast_inv,e]⟩⟩

lemma add (h : Dial x) (g : Dial y) : Dial (x+y) :=
  ⟨h.1.map₂ g.1 _, (ev_and.mpr ⟨h.2,g.2⟩).mono fun ⟨⟨q,e⟩,⟨r,d⟩⟩ =>
    ⟨q+r, by simp only [Rat.cast_add,e,d]⟩⟩

lemma sub (h : Dial x) (g : Dial y) : Dial (x-y) :=
  ⟨h.1.map₂ g.1 _, (ev_and.mpr ⟨h.2,g.2⟩).mono fun ⟨⟨q,e⟩,⟨r,d⟩⟩ =>
    ⟨q-r, by simp only [Rat.cast_sub,e,d]⟩⟩

lemma mul (h : Dial x) (g : Dial y) : Dial (x*y) :=
  ⟨h.1.map₂ g.1 _, (ev_and.mpr ⟨h.2,g.2⟩).mono fun ⟨⟨q,e⟩,⟨r,d⟩⟩ =>
    ⟨q*r, by simp only [Rat.cast_mul,e,d]⟩⟩

lemma div (h : Dial x) (g : Dial y) : Dial (x/y) :=
  ⟨h.1.map₂ g.1 _, (ev_and.mpr ⟨h.2,g.2⟩).mono fun ⟨⟨q,e⟩,⟨r,d⟩⟩ =>
    ⟨q/r, by simp only [Rat.cast_div,e,d]⟩⟩

lemma base : Dial σ0 := inv (natural (by upar))
lemma span : Dial e := inv (natural (by upar))
lemma fee : Dial ι := inv (natural (by upar))

lemma congr (h : Dial x) (d : Ev (x = y)) : Dial y :=
  ⟨h.1.congr d, filter_all _ => by obtain ⟨q,r⟩ := ¡h.2; exact ⟨q,r.trans ¡d⟩⟩

lemma aperture (a : Aperture) : Dial (apσ a) := by
  have s : Std ReaderLvl (apM a) := by cases a <;> upar
  have two : Dial 2 := num
  refine ((one.sub (two.mul fee)).div (two.mul (natural s))).congr ?_
  cases a <;> exact .of_forall rfl

lemma wide : Dial σW := aperture .W

lemma ap (a : Hy Aperture) : Dial (apσ a) := by
  obtain ⟨b,d⟩ := fixed a
  exact (aperture b).congr (d.mono fun e => congrArg _ e.symm)

lemma lift (a : Hy Aperture) : Dial (liftσ a) := by
  obtain ⟨b,d⟩ := fixed a
  refine congr (x := liftσ b) ?_ (d.mono fun e => congrArg _ e.symm)
  cases b
  case I => exact .div (.add wide (aperture .I)) num
  all_goals exact .div (.add (aperture .I) (aperture .R)) num

end Dial

-- fixed conditions can be tested without using workload data

lemma control {E : Type} [Coords E] (p : Hy Prop) [∀ [UIdx], Decidable p] {y n : Var E}
    (a : C W y) (b : C W n) : C W (if p then y else n) := by
  by_cases h : Ev p
  · exact a.congr (here_all (ite_eq_left ¡h).symm)
  · exact b.congr (here_all (ite_eq_right ¡(ev_not.mpr h)).symm)

/-! ## Ingredients independent of the tape -/
local instance [Point] : Fact Scale.Ok := ⟨session_ok⟩

/-- A key varying across a workload, with path fixed across rows.
`ref` disregards the year and cycle, keeping just this fixed shape. -/
structure Strip where
  path : Hy Route
  i : Var ℤ
  y : Var ℕ

def Strip.ref (x : Strip) : Hy Key := ⟨0,0,x.path⟩
def Strip.k (x : Strip) : Var Key := ⟨x.i,x.y,x.path⟩

lemma sign (i : Fin 4) {z : Var ℂ} (c : C W z) : C W (Setup.signed i z) := by
  unfold Setup.signed
  by_cases h : i < 2
  · simp only [ite_eq_left h]; exact c
  · simp only [ite_eq_right h]; exact c.conj

lemma Rate.power {x : Var ℝ} (h : Rate W x) {j : Hy ℕ} (sj : Std YY j)
    (half : ∀ [Point], Active W → Cost 0 x) :
    C W ((x : ℂ)^j) :=
  h.number.pow_stage (sj.mono YY_le_TicketLvl) fun a =>
    (by simpa only [Real.rpow_zero] using
      ((half a).ofReal.pow_zero_cost sj).bound.mono Precision.low.sub_le)

variable [Device] [Built] {x : Strip}

/-- Scale settings for a run. -/
structure Sound (W : Work) (x : Strip) : Prop where
  gear [Point] : Active W → Gearing x.k
  h : Rate W x.k.h
  prev : Rate W x.k.hIn
  dil : C W x.k.frame.d
  shift : C W x.k.frame.ξ

namespace Sound

variable (s : Sound W x)
include s

lemma span : Rate W x.k.frame.span :=
  s.h.pow (.div Dial.span Dial.num)

lemma T : Rate W x.k.T :=
  s.h.pow (.mul .num .wide)

lemma H : Rate W x.k.frame.H := s.h.pow (Dial.ap x.ref.ap)
lemma lift (i : Hy (Fin 4)) : Rate W (x.k.frame.HIn i) :=
  s.prev.pow (Dial.lift (Gearing.feeder x.ref i))

lemma tiny : Rate W x.k.t :=
  s.h.pow (.mul .num .fee)

lemma band : Rate W x.k.W :=
  s.prev.ratio (s.prev.pow (.sub .one (.div .span .num)))

lemma rad : Rate W x.k.rad := s.h.pow Dial.base
lemma wide : Rate W x.k.wide := s.h.pow Dial.wide
lemma spread : Rate W x.k.spread := s.prev.pow
  (.mul ⟨.const _, .of_forall ⟨1.5, Rat.cast_ofScientific ..⟩⟩ .base)

lemma tax : C W x.k.tax :=
  control (x.ref.dark = true) (s.h.pow .fee).number Comp.one_complex

lemma fee (n : Hy ℕ) : C W (x.k.fee n)⁻¹ := by
  simp only [Key.fee, Key.tax, apply_ite Inv.inv, inv_one]
  exact control (n = x.ref.mark)
    (control (x.ref.dark = true) (s.h.pow .fee).inv .one_complex) .one_complex

variable (n : Hy ℕ)
lemma stage_dil : C W (x.k.stage 0 n).d :=
  control (n ≤ 70) .zero s.dil

lemma stage_shift : C W (x.k.stage 0 n).ξ :=
  control (n ≤ 70) .zero s.shift

lemma tempoInv : C W (Complex.ofReal (1 + (x.k.stage 0 n).d)⁻¹) := by
  have r : Rate W (1 + (x.k.stage 0 n).d) :=
    ⟨Comp.one.add (s.stage_dil n), .of fun a => ((s.gear a).slope n).pos,
      fun a => by simpa using ((s.gear a).slope n).lower.mono Precision.low.sub_le⟩
  exact (r.val.inv r.sep).ofReal

lemma tap [Pulp] (r : Var Reel) (t : Tap) :
    C W (weight (x.k.recipe r) n t) := by
  have a := s.T.inv.mul_complex (s.tempoInv n)
  have b := a.mul_complex (Comp.I.mul_complex s.h.number)
  have f := s.h.number.div_complex Comp.I
    (fun _ => by simp only [Complex.norm_I]; exact .refl _)
  have g := s.band.div (f.mul_complex s.H.inv)
  have j : C W ((↑x.k.t / x.k.frame.span : ℂ)⁻¹) := by
    simpa only [inv_div] using s.tiny.div s.span.number
  cases t with
  | sh => exact (a.mul_complex (s.stage_shift n).ofReal).neg
  | raise i => exact b.mul_complex (s.tiny.div (sign i
      ((s.prev.div Comp.I.neg).mul_complex (s.lift i).number)))
  | lower => exact b.mul_complex (s.span.div s.tiny.number)
  | det => exact s.band.div (s.stage_dil n).ofReal
  | up => exact s.band.div ((Comp.one_complex.add (s.stage_dil n).ofReal).mul_complex j)
  | initDet => exact s.band.div Comp.zero.ofReal
  | initUp => exact s.band.div ((Comp.one_complex.add Comp.zero.ofReal).mul_complex j)
  | diff | initDiff => exact g
  | wrap i => exact s.tiny.div (s.T.div (s.lift i).number)
  | cut i => exact sign i (s.band.div (s.T.div (Comp.I.mul_complex s.prev.number)))

variable {j : Hy ℕ}
lemma t_power (sj : Std YY j) : C W ((x.k.T : ℂ)^j) :=
  s.T.power sj fun a => (s.gear a).T.cost.mono (by upar)

lemma band_power (sj : Std YY j) : C W ((x.k.W : ℂ)^j) :=
  s.band.power sj fun a => (s.gear a).band.cost.mono (by upar)

lemma film_power (sj : Std YY j) : C W ((Complex.ofReal (x.k.T/x.k.wide))^j) :=
  (s.T.ratio s.wide).power sj fun a => ((s.gear a).T.cost.div (s.gear a).wide).mono (by upar)

lemma save {c : Hy Chan} {p : Hy Powers} (hc : Std YY c) (hp : Std YY p) :
    C W (x.k.save c p) :=
  (s.rad.power (hc.map fun d => d.2.card) (fun a => (s.gear a).rad.cost.mono (by upar))).mul_complex
    (s.tiny.power (hp.map deg) (fun a => (s.gear a).tiny.cost.mono (by upar)))

lemma pre {b : Hy Mono} (hb : Std YY b) (sj : Std YY j) : C W (x.k.pre b j) := by
  refine Comp.mul_complex ?_ (s.band_power sj)
  refine ((s.h.pow Dial.fee).power (hb.map Multiset.card) ?_).congr ?_
  · exact fun a => (raised (s.gear a).h (by upar)).cost.mono (by upar)
  · exact here_all by simp only [Real.rpow_mul_natCast (¿s.h.pos).le, Complex.ofReal_pow]

end Sound

section
omit [Device] [Built]

lemma real_inverse {n : Hy ℕ} (hn : Std YY n) : C W ((n : ℝ)⁻¹) :=
  .rational_std ((hn.mono YY_le_TicketLvl).map fun i => (i:ℝ)⁻¹) (.of_forall ⟨(n:ℚ)⁻¹, by simp⟩)

lemma inverse_nat {n : Hy ℕ} (hn : Std YY n) : C W ((n : ℂ)⁻¹) := by
  simpa using (real_inverse (W := W) hn).ofReal

variable {m n : Var Mask}

lemma mask_zero : Mx W 0 := fun _ _ _ _ _ => ⟨Comp.zero, Comp.zero⟩
lemma mask_one : Mx W 1 := fun _ _ _ _ _ => ⟨Comp.one_complex, Comp.one_complex⟩

lemma scale {z : Var ℂ} (c : C W z) (a : Mx W m) : Mx W (z • m) :=
  fun _ r v d h => ⟨(c.mono r).mul_complex (a r v d h).1, (c.mono r).mul_complex (a r v d h).2⟩

lemma adjust (a : Mx W m) (e : Here W (m = n)) : Mx W n :=
  fun _ r v d h => ⟨(a r v d h).1.congr (here_all by simp only [¿(e.mono r)]),
    (a r v d h).2.congr (here_all by simp only [¿(e.mono r)])⟩

lemma chooseMask (p : Hy Prop) [∀ [UIdx], Decidable p] (a : Mx W m) (b : Mx W n) :
    Mx W (if p then m else n) := by
  by_cases h : Ev p
  · exact adjust a (here_all (ite_eq_left ¡h).symm)
  · exact adjust b (here_all (ite_eq_right ¡(ev_not.mpr h)).symm)
end

/-! ## Reading the tape

First, sufficient numerical inputs and their use.
-/

open Split

section
variable [Pulp]

/-- Sufficient tape data: the rates plus executable reel entries. -/
structure Playing (W : Work) (x : Strip) (r : Var Reel) : Prop extends Sound W x where
  ready : Ready x.ref.plan x.ref.last
  load [Point] : Active W → Loaded x.k r
  tilt {n : Hy ℕ} : Ev (n < x.ref.last) → C W (r.tilt n)
  light {b : Hy Mono} {s : Hy Strike} : Ev (b ∈ x.ref.plan.xs) → Ev (s ∈ x.ref.plan.strikes) →
    ∀ i : SymIx, C W (r.light b s i)
  ink {n : Hy ℕ} {a : Hy (Multiset Pass.Arg)} : Ev (n ≤ x.ref.last) →
    Ev (a.card ≤ Pass.inkDepth) → ∀ i j : SymIx, C W (r.row n a i j)

namespace Playing

variable {r : Var Reel} (s : Playing W x r) {n : Hy ℕ} {b z : Hy Mono} {o : Hy Orders}
include s

lemma coil (hn : Ev (n ≤ x.ref.last))
    (hb : Ev (b ∈ x.ref.plan.xs)) (hz : Ev (z ∈ x.ref.plan.xs))
    (ho : Ev (o ∈ x.ref.plan.coils)) (i j : SymIx) :
    C W ((x.k.recipe r).coil n b z o i j) := by
  have u := s.ready.coils ho
  have l := u.map Prod.fst
  have m := u.map Prod.snd
  simp only [Key.recipe, coil_eq]
  refine ((s.t_power l).mul_complex (s.band_power m)).mul_complex
    (Comp.mul_complex ?_ (s.ink hn (coil_size hb hz ho) i j))
  simp only [Split.coeff, Pi.one_apply, mul_one]
  exact control _ ((inverse_nat (by ustd [s.ready.xs hb,s.ready.xs hz,l])).mul_complex
    (inverse_nat (m.map Nat.factorial))) .zero

variable [PulpExec]
lemma raw (hn : Ev (n < x.ref.last)) (hb : Std YY b) {j : Hy ℕ} (sj : Std YY j) :
    Mx W (x.k.raw r n b j) :=
  chooseMask (0 ∈ b) mask_zero fun _ q _ c h =>
    PulpExec.mask (x.ref.lens n) ((s.tilt hn).mono q)
      (fun a => (s.load (a.up q)).tilt hn) (hb.map sides) sj c h

variable [Shapes] [PulpOK] [SpecTheory]

lemma layer (hn : Ev (n < x.ref.last)) (hb : Std YY b) (ho : Std YY o) :
    Mx W (x.k.plan.layer (x.k.recipe r) n b o) := by
  have l := ho.map Prod.fst
  have j := ho.map Prod.snd
  have a := s.raw hn hb j
  refine adjust (m := x.k.film r n b o) ?_ (.of fun h => ((s.load h).layer hn hb ho).mono Eq.symm)
  refine scale ((s.fee n).mul_complex (s.pre hb j)) (chooseMask (n ∈ x.ref.train)
    (chooseMask (o.1 = 0) a mask_zero) (scale ?_ mask_one))
  exact ((s.film_power l).mul_complex (inverse_nat (l.map Nat.factorial))).mul_complex
    (Compile.deriv a (fun h => (s.load h).raw hn hb j)
      ((std_apM (x.ref.lens n)).map (2*·)) l .zero).1

lemma busy : Busy W x.ref.plan x.ref.last (x.k.recipe r) where
  toReady := s.ready
  good a := (s.load a).refl
  weight _ := s.tap _ _
  gate := s.light
  coil := s.coil
  layer hn hb hz ho :=
    s.layer hn ((s.ready.xs hb).map₂ (s.ready.xs hz) (·+·)) (s.ready.films ho)

lemma issue {c : Hy Chan} (hc : Ev (c ∈ channels)) {p : Hy Powers} (hp : Std YY p)
    {v : Var ℝ} (cv : C W v) (hv : Here W (|v| ≤ 2)) (q : Bool) :
    C W (side q (x.k.issue (x.k.recipe r) c p) v) := by
  have f := s.ready.state (x := c.2) (.of_forall le_rfl)
    (hc.mono fun t => x.ref.mem_xs.mpr ((mem_channels _).mp t)) c.1
  have a := s.tax.mul_complex ((s.save (std_channels.of_mem_fs hc) hp).mul_complex
    (f.value (s.busy.test cv hv) hp q).eval)
  cases q <;> exact a

end Playing

end

/-! ## The gate input -/

section
omit [Device] [Built]
open Taylor

omit [SmoothBranching.CPU.Session] in
lemma cap : Std ReaderLvl order := by upar

lemma powerMon {n : ℕ} {b : Hy (Multiset (Fin n))} {z : Var (V n)} (sb : Std ReaderLvl b)
    (c : C W z) : C W (powMon b z) := by
  simp only [powMon_eq_prod]
  exact Comp.product _ _ fun i _ => (c.app i).pow_std (sb.map (·.count i))

lemma taylor {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
    [CoordSpace E] {f : Var (V m → E)} (e : HaloExec .low W f)
    (g : ∀ [Point], Active W → Fine f)
    {z : Var (V m)} (c : C W z) :
    C W (Taylor.cut order f z) := by
  have s := cap.map (through (Fin m))
  refine Comp.sum_std _ ((s.map Finset.card).mono Pl.early.le) _ ?_
  intro b t
  have sb := s.of_mem_fs t
  have l := t.mono mem_through.mp
  have d := real_inverse (W := W) ((sb.map fact).mono (by decide))
  have step := Budget.level_mono YY_le_TicketLvl
  refine (d.mul (powerMon sb c)).smul (Comp.taylor_coeff f (sb.mono Pl.early.le) (.const 1)
    ⟨order, cap, by simpa using l⟩ ?_ ?_)
  · intro _ a y h _
    have q := g a (x := y) (fun e => h (e.mono step))
    have v : Ev (b.card+1 ≤ J-1) :=
      (ev_and.mpr ⟨l, show Ev (order+1 ≤ J-1) by upar⟩).mono fun r =>
        (Nat.add_le_add_right r.1 1).trans r.2
    exact ⟨(q.of_le v).cd, (q.iter v).mono (step.trans Pl.stage_le_poly)⟩
  · exact fun y d t => e.app d fun a => fun e => (t a).1 (e.mono step)

lemma rotate {j : Hy Counts} (hj : Std YY j) : C W (rotateTags j) :=
  Comp.product _ _ fun i _ =>
    sign i (Comp.I.pow_stage ((hj.map (· i)).mono YY_le_TicketLvl) fun _ => by
      simp only [norm_pow,Complex.norm_I,one_pow]
      exact .refl _)

lemma tag {d : Hy ℕ} (sd : Std YY d) {p : Var (Tagged.P (Fin 4))}
    (e : Tagged.RunsP Quad.driverLvl Pl W p)
    {b : Hy (Multiset (Fin 4))} (sb : Std YY b) (j : Hy Counts) :
    C W (pickTag d p b j) := by
  have s := sd.map (through (Fin 4))
  refine (Comp.sum_std _ ((s.map Finset.card).mono YY_le_TicketLvl) _ ?_).mul_complex
    (inverse_nat (sb.map fact))
  intro t ht
  have st := s.of_mem_fs ht
  refine Comp.smul (.rational_std ?_ (ht.mono fun h => dual_rat (mem_through.mp h) _)) (e ?_ ?_)
  · exact (show Std YY (dual d b t) from by ustd [sd,sb,st]).mono YY_le_TicketLvl
  · exact .pi_fixed (fun i => .nat_std ((st.map (·.count i)).mono YY_le_TicketLvl))
  · intro i n _
    exact control _ .one_complex .zero

lemma pegged {d : Hy ℕ} (sd : Std YY d) {p : Var (Tagged.P (Fin 4))}
    (e : Tagged.RunsP Quad.driverLvl Pl W p) {z : Hy Strike} (sz : Std YY z) :
    C W (peg d p z) :=
  let r := sd.map (·-1)
  let s := r.map (through (Fin 4))
  Comp.sum_std _ ((s.map Finset.card).mono YY_le_TicketLvl) _ fun _ h =>
    control _ ((tag r e (s.of_mem_fs h) _).mul_complex (rotate (sz.map Prod.snd))) .zero

lemma tx_n {n : ℕ} {t : Var ℝ} {y : Var (V n)}
    (c : C W t) (d : C W y) : C W (tx t y) :=
  Comp.pi_fixed fun i => by
    cases i using Fin.cases
    · exact c
    · exact d.app _

end

namespace Sound
variable (s : Sound W x)
include s

lemma gain : C W x.k.gain := by
  have r := s.prev.ratio s.h
  refine (r.val.rpow ?_ r.pos r.sep ?_).mul ((Comp.ofNat.mul Comp.real_pi).pow _)
  · exact (Comp.ofNat.mul (Comp.decimal.mul ((Comp.nat_std
      ((show Std YY S from by upar).mono YY_le_TicketLvl)).sub Comp.decimal))).add Comp.ofNat
  · intro _ a
    exact ((show Cost 0 ((x.k.hIn/x.k.h)^(4*Param.a+2)) from
      (((s.gear a).input.div (s.gear a).h).rpow (by upar)).cost.mono
        (by upar)).real_one.mono Precision.low.sub_le)

open Quad

lemma tuned [ReaderExecAPI] {m : Var Fld} (c : ReadExec .low W (cal.time x.i) m) :
    ReadExec .low W (cal.time x.i) (x.k.tuned m) :=
  ⟨c.comp.smul (s.h.ratio s.prev).val, fun a => (s.gear a).tuned (c.unit a)⟩

open Stab
variable [Bench] [Colors]

lemma shade (i : Fin 4) {u : Var (Quad.Vars → ℝ)} (c : C W u) :
    C W (x.k.shadeAt i u) := by
  have e : C W (x.k.spread • fun j => u (.x j)) :=
    s.spread.val.smul (Comp.pi_fixed fun j => c.app _)
  have b := s.prev.pow .base
  refine (b.val.inv b.sep).smul (tx_n (e.app _) (Comp.pi_fixed fun j => ?_))
  exact e.app ((Key.axes (.into ⟨x.ref.w.src, i⟩) j).succ)

omit s [Device] [Built] [Bench] [Colors] [SmoothBranching.CPU.Session] in
lemma small {z : Hy Mono} (h : Ev (z.card ≤ order)) : Std ReaderLvl z :=
  (cap.map (Taylor.through _)).of_mem_fs (h.mono Taylor.mem_through.mpr)

lemma leaf {b : Hy Input} (hb : Ev (b ∈ inputs)) (i : Fin 4) :
    Cell.Runs Pl W (x.k.leaf b i) := by
  have h := small (hb.mono fun v => (mem_channels _).mp ((mem_inputs _).mp v i))
  intro _ _ _ c t
  exact control _ ((powerMon h (s.shade i c)).ofReal.mul_complex (t i 0 (.const _))) .zero

end Sound

/-! ## Supplying the data -/

open Stab Quad

variable [Schedule] [Program] [Annual]

/-- Settings at which we will read in all input data. Workload
nonempty so we can infer static validity (e.g., that the wire
belongs to the circuit). -/
structure Export (W : Work) (x : Strip) : Prop extends Sound W x where
  active : ∃ _ : Point, Active W
  status [Point] : Active W → Licensed x.k
  feasible : Trial.Feasible .low W x.k.rc
  year : YearHere W x.k.out

namespace Export
variable (s : Export W x)
include s

lemma static_fact {Q : Prop} (g : ∀ [Point], Licensed x.k → Q) : Q := by
  obtain ⟨_,a⟩ := s.active
  exact g (s.status a)

lemma ready : Ready x.ref.plan x.ref.last := s.static_fact fun h => h.toReady

lemma roundAt [DeviceOK] [PeriodExec] [ReaderExecAPI] {m : Var Fld}
    (c : ReadExec .low W (cal.time x.i) m) {n : Hy ℕ} (sn : Std YY n) :
    ReadExec .low W (cal.time (Shine.roundAt x.ref.w x.i x.y n)) m :=
  c.rebase (((Comp.nat_std (sn.mono YY_le_TicketLvl)).mul s.year.slip).mul
    PeriodExec.period |>.congr (here_all by
      dsimp only
      rw [Shine.roundAt,Calendar.time_add,add_sub_cancel_left,Calendar.time,
        Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
      rfl))

variable [Bench] [Stock] [Colors] [ColorsOK] [ColorsExec]

omit [ColorsOK] in
lemma paper : Hinge.LogicExec .low W x.k.paper :=
  ColorsExec.logic s.feasible.req (g := x.ref.w.src) (s.static_fact fun h => h.emitter) x.i

lemma inside {u : Var (V 4)} (cu : C W u) : C W (x.k.inside u) := by
  have z := (s.spread.val.inv s.spread.sep).smul
    (taylor s.paper.offset (fun a => (s.status a).offset) (s.T.val.smul cu))
  refine .pi_fixed (fun i => ?_)
  cases i
  case x => exact z.app _
  all_goals exact Comp.zero

lemma back {b : Hy Mono} (hb : Ev (b ∈ x.ref.plan.xs)) {u : Var (V 4)} (cu : C W u) :
    C W (x.k.back b u) := by
  have sb := Sound.small (hb.mono x.ref.mem_xs.mp)
  have z := s.T.val.smul cu
  have y := taylor s.paper.patch (fun a => (s.status a).patch) z
  exact (s.gain.mul (taylor s.paper.jac (fun a => (s.status a).jac) z)).mul
    (powerMon sb (tx_n (y.app _) (Comp.pi_fixed fun i => y.app i.succ.succ)))

variable [Scope] [Driver] [DriverOK] [ReaderExecAPI]
variable {m : Var Fld} (c : ReadExec .low W (cal.time x.i) m)
    {b : Hy Input} (hb : Ev (b ∈ inputs))
include c hb

lemma light {r : Hy Mono} {z : Hy Strike} (hr : Ev (r ∈ x.ref.plan.xs))
    (hz : Ev (z ∈ x.ref.plan.strikes)) (i : SymIx) :
    C W (x.k.light m b r z i) := by
  have spark : Cell.Runs Pl W (x.k.spark m b) :=
    DriverOK.comp (g := x.ref.w.src) (s.static_fact fun h => h.gate)
      s.feasible s.prev.val .zero (s.tuned c) (s.leaf hb)
      (fun a => ⟨(s.status a).run, fun j t => ((s.gear a).leaf hb j t).1⟩)
  refine pegged (by upar) ?_ (s.ready.strikes hz)
  exact fun u t => (s.back hr u).smul (spark i (s.inside u) t)

open Pass

lemma play [DeviceOK] [PeriodExec] [Ink] [InkOK] [InkExec] [Shapes] [Pilot] [Paint]
    [Pulp] [ShineOK] : Playing W x (x.k.clean m b) where
  toSound := s.toSound
  ready := s.ready
  load a := (s.status a).loaded (c.unit a) hb
  light := s.light c hb
  tilt {n} hn := s.feasible.tilt (e := layout.link x.path n) (s.static_fact (fun h => h.link hn))
  ink {n _} hn ha i j :=
    (InkExec.jet s.feasible (h := layout.span x.path n) (fun a => (s.status a).span hn)
      (s.roundAt c (s.ready.length.of_le hn)) ha).entry i j

end Export

/-! ## Assembly -/

variable [DeviceOK] [BuiltOK] [WireOK] [WriterMap] [ScheduleOK] [AnnualOK] [WireExec] [AnnualExec]

lemma supply (ac : ∃ _ : Point, Active W)
    (year : YearHere W x.y) (plate : PlateHere W (cal.label x.i))
    (send : ∀ [Point], Active W → Send x.ref.w x.i x.y) :
    Export W x := by
  have auth : ∀ [Point], Active W → Licensed x.k :=
    fun a => license (send a)
  have sw : Std YY x.ref.w := by
    obtain ⟨_,a⟩ := ac
    exact std_wire (send a).mem
  have out : YearHere W x.k.out := by
    by_cases h : Ev (x.ref.w.src.kind = .transfer)
    · exact year.next.congr (here_all (ite_eq_left ¡h).symm)
    · exact year.congr (here_all (ite_eq_right ¡(ev_not.mpr h)).symm)
  have sep [Point] {z : Hy ℝ} (r : ExactCost 1 z) : 1 ≲[Pl.poly] z :=
    (Precision.low.hh_rpow (.const 1)).2.trans (r.lower.mono Precision.low.sub_le)
  exact {
    active := ac
    status := auth
    feasible := plate.feasible Precision.low_enabled
    year := out
    gear a := (auth a).toGearing
    h := ⟨out.wavelength, here_all cal.h_pos _, fun a => sep (auth a).h⟩
    prev := ⟨year.wavelength, here_all cal.h_pos _, fun a => sep (auth a).input⟩
    dil := WireExec.dil out sw
    shift := WireExec.shift out sw
  }

open Pass

variable [Bench] [Stock] [Scope] [Colors] [ColorsOK] [ColorsExec] [Driver] [DriverOK]
variable [Shapes] [Pilot] [Paint] [Ink] [InkOK] [InkExec] [Pulp] [PulpOK] [PulpExec] [ShineOK]
variable [PeriodExec] [ReaderExecAPI] [SpecTheory] [Cabinet] [Installed]

lemma result {w : Hy Wire} {i : Var ℤ} {y : Var ℕ} {m : Var Fld}
    (year : YearHere W y) (plate : PlateHere W (cal.label i))
    (send : ∀ [Point], Active W → Send w i y)
    (read : ReadExec .low W (cal.time i) m)
    (c : Hy Chan) (b : Hy Input) (p : Hy Powers)
    {v : Var ℝ} (cv : C W v) (hv : Here W (|v| ≤ 2)) (q : Bool) :
    C W (side q (instr i w m c b p) v) := by
  by_cases ac : ∃ _ : Point, Active W
  swap
  · exact Comp.zero.congr (.of fun a => (ac ⟨_,a⟩).elim)
  by_cases e : Ev (c ∈ channels ∧ b ∈ inputs ∧ p ∈ powers order)
  · refine (Comp.sum_univ (fun a => side q ((keyFor w i y a).write m c b p) v) ?_).congr
      (.of fun h => (recorded (send h) e.left e.right.left e.right.right m).mono fun t => ?_)
    · intro a
      exact ((supply (x := ⟨⟨w,a⟩,i,y⟩) ac year plate send).play read e.right.left).issue
        e.left (std_power e.right.right) cv hv q
    · cases q <;> simp [t, side, Prod.fst_sum, Prod.snd_sum]
  · exact Comp.zero.congr (.of fun a => filter_all _ => by
      dsimp only
      rw [¡(Installed.records (send a)), record, restrict, ite_eq_right ¡(ev_not.mpr e)]
      cases q <;> rfl)

omit [SmoothBranching.CPU.Session] in
theorem cabinetExec : CabinetExec where
  comp year plate send _ read c b p _ r _ cv hv :=
    let h := result (year.mono r) (plate.mono r) (fun a => send (a.up r))
      (read.mono r) c b p cv hv
    ⟨h false, h true⟩

end Execute

end NF
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Spec.makeCoreExec
  SmoothBranching.CPU.Spec.NF.Execute.cabinetExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
