module

public import OAI.Analysis.HeatKernel.LebesgueEstimates
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Equation
public import OAI.Analysis.Volterra.Continuation
public import OAI.Analysis.VectorCalculus.Basic
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies

/-! # Complex shifts of mild solutions

The shifted Volterra equation (`Equation`, `step`) dilates time
and introduces a translation linear in time in the heat kernels.
Short-time power bounds and holomorphy of the kernels in a suitable
shift domain imply that the solution is holomorphic in shifts and
initial data (`Equation.short`).

For real shift parameters, solutions are just translated and
time-rescaled (`LpFormula.shift`). Hence holomorphy in the shifts
gives regularization, used in both `Strong` and `BoundedMild`.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.BoundedMild

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory Filter Topology

namespace AnalyticTranslation
open scoped FastNormed FastVector FastLp Real ENNReal ContDiff

namespace Shift

/-! ## Bounds for complex shifted operators -/

section
open Metric

/-- Parameters: time dilation, spatial shift (at final time `T`). -/
abbrev Params := ℂ × C3

def domain (T : ℝ) : Set Params := ball 1 (1 / 2) ×ˢ ball 0 √T

theorem isOpen_domain (T) : IsOpen (domain T) := isOpen_ball.prod isOpen_ball

variable {a p T ν t : ℝ} {q : Params}

theorem one_mem_left : (1 : ℂ) ∈ ball (1 : ℂ) (1 / 2) := mem_ball_self (by norm_num)

theorem one_mem {z : C3} (hz : ‖z‖ < √T) : (1, z) ∈ domain T :=
  ⟨one_mem_left, mem_ball_zero_iff.mpr hz⟩

theorem dilation_norm (hq : q ∈ domain T) : ‖q.1‖ ≤ 2 := by
  have hd := mem_ball.mp hq.1
  have := norm_le_norm_sub_add q.1 1
  rw [dist_eq_norm] at hd
  rw [norm_one] at this
  linarith

theorem dilation_re (hq : q ∈ domain T) : 1 / 2 ≤ q.1.re := by
  have h := mem_ball.mp hq.1
  rw [dist_comm, dist_eq_norm] at h
  have hk := Complex.re_le_norm (1 - q.1)
  rw [Complex.sub_re, Complex.one_re] at hk
  linarith

/-- Diffusion and shift over time `t`. -/
def step (ν T : ℝ) (q : Params) (t : ℝ) : ℂ × C3 :=
  (↑ν * (q.1 * t), (t / T) • q.2)

theorem step_diff (ν T t) : Differentiable ℂ (fun q => step ν T q t) := by
  unfold step
  refine ((differentiable_const _).mul (differentiable_fst.mul (differentiable_const _))).prodMk ?_
  simp only [← Complex.coe_smul]
  fun_prop

theorem step_cont (ν T q) : Continuous (step ν T q) := by
  unfold step
  fun_prop

theorem step_re : (step ν T q t).1.re = ν * (q.1.re * t) := by
  simp [step]

theorem step_pos (hν : 0 < ν) (hq : q ∈ domain T) (ht : 0 < t) :
    0 < (step ν T q t).1.re := by
  have : 0 < q.1.re := lt_of_lt_of_le (by norm_num) (dilation_re hq)
  rw [step_re]
  positivity

theorem step_sector (hν : 0 < ν) (hq : q ∈ domain T) (ht : 0 < t) :
    (step ν T q t).1 ∈ heatSector 4 := by
  refine ⟨(step_pos hν hq ht).le, ?_⟩
  change _ ≤ 4 * (step ν T q t).1.re
  rw [step_re, show 4 * (ν * (q.1.re * t)) = ν * ((4 * q.1.re) * t) by ring]
  simp only [step, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le,
    Real.norm_of_nonneg ht.le]
  have : ‖q.1‖ ≤ 4 * q.1.re := by linarith [dilation_re hq, dilation_norm hq]
  gcongr

theorem step_snd (hq : q ∈ domain T) (ht : 0 < t) (htT : t ≤ T) :
    ‖(step ν T q t).2‖ ^ 2 ≤ t := by
  have hT := ht.trans_le htT
  have h := (mem_ball_zero_iff.mp hq.2).le
  rw [step, norm_smul, Real.norm_of_nonneg (show 0 ≤ t / T by positivity), mul_pow]
  calc
    _ ≤ (t / T) ^ 2 * (√T) ^ 2 := by gcongr
    _ = t / T * t := by rw [Real.sq_sqrt hT.le]; field_simp
    _ ≤ t := mul_le_of_le_one_left ht.le ((div_le_one hT).mpr htT)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Holomorphic shifted evolution operators, with a power bound of order
`p` for viscosity at least `a`. -/
structure Bounds (a p : ℝ) (F : ℂ × C3 → X →L[ℂ] Y) : Prop where
  diff {z} : 0 < z.1.re → ∀ x,
    DifferentiableAt ℂ (fun u => F u.1 u.2) (z, x)
  bound : ∃ C, 1 ≤ C ∧ ∀ {ν T q}, a ≤ ν → q ∈ domain T → ∀ {t}, 0 < t → t ≤ T →
    ‖F (step ν T q t)‖ ≤ C * t ^ p

theorem bounds_of_exp (ha : 0 < a) (hp : p ≤ 0) {F : ℂ × C3 → X →L[ℂ] Y}
    (hd : ∀ {z}, 0 < z.1.re → DifferentiableAt ℂ F z)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ {z : ℂ}, 0 < z.re → z ∈ heatSector 4 → ∀ b,
      ‖F (z, b)‖ ≤ C * Real.exp (C * ‖b‖ ^ 2 / z.re) * z.re ^ p) :
    Bounds a p F := by
  constructor
  · intro z hz x
    exact ((hd hz).comp (z, x) differentiableAt_fst).clm_apply differentiableAt_snd
  obtain ⟨C, hC, hb⟩ := hb
  let d := a * (1 / 2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨max 1 (C * Real.exp (C / d) * d ^ p), le_max_left .., ?_⟩
  intro ν T q hν hq t ht htT
  let z := step ν T q t
  have hn := ha.trans_le hν
  have hz : 0 < z.1.re := step_pos hn hq ht
  have hr : d * t ≤ z.1.re := by
    unfold z d
    rw [step_re, ← mul_assoc]
    have hk := dilation_re hq
    gcongr
  have he : C * ‖z.2‖ ^ 2 / z.1.re ≤ C / d := by
    calc
      _ ≤ C * t / (d * t) := by
        gcongr
        exact step_snd hq ht htT
      _ = _ := by field_simp
  calc
    _ ≤ _ := hb hz (step_sector hn hq ht) z.2
    _ ≤ C * Real.exp (C / d) * (d * t) ^ p :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le)
        (Real.rpow_le_rpow_of_nonpos (by positivity) hr hp) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow hd.le ht.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

theorem bounds_heat (ha : 0 < a) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Bounds a 0 (Function.uncurry (heatShiftLp (E := C3) r r)) := by
  rw [← heatGain_self 3 r]
  exact bounds_of_exp ha (by simp)
    (fun {z} hz => differentiableAt_heatShiftLp le_rfl hz z.2)
    (norm_heatShiftLp_le le_rfl 4)

theorem bounds_stokes (ha : 0 < a) {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]
    (hrs : r ≤ s) (he : heatGain 3 r s - 1 / 2 = p) (hp : p ≤ 0) :
    Bounds a p (Function.uncurry (stokesShiftLp r s)) := by
  subst p
  exact bounds_of_exp ha hp (fun {z} hz => differentiableAt_stokesShiftLp hrs hz z.2)
    (norm_stokesShiftLp_le hrs 4)

variable {X' Y' : Type} [NormedAddCommGroup X'] [NormedSpace ℂ X']
    [NormedAddCommGroup Y'] [NormedSpace ℂ Y']

theorem diff_comp {f : X → Y} {g : Y → X'} {x}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g (f x)) :
    DifferentiableAt ℂ (fun y => g (f y)) x :=
  hg.comp x hf

theorem Bounds.prod {F : ℂ × C3 → X →L[ℂ] Y} {G : ℂ × C3 → X' →L[ℂ] Y'}
    (hF : Bounds a p F) (hG : Bounds a p G) :
    Bounds a p (fun z => (F z).prodMap (G z)) := by
  constructor
  · intro z hz x
    have h₁ : DifferentiableAt ℂ (fun u => (u.1, u.2.1)) (z, x) := by fun_prop
    have h₂ : DifferentiableAt ℂ (fun u => (u.1, u.2.2)) (z, x) := by fun_prop
    exact (diff_comp h₁ (hF.diff hz x.1)).prodMk (diff_comp h₂ (hG.diff hz x.2))
  obtain ⟨C, hC, hc⟩ := hF.bound
  obtain ⟨D, hD, hd⟩ := hG.bound
  refine ⟨max C D, hC.trans (le_max_left ..), ?_⟩
  intro ν T q hν hq t ht htT
  have hp : 0 ≤ t ^ p := by positivity
  have hb : 0 ≤ max C D * t ^ p :=
    mul_nonneg (le_max_of_le_left (zero_le_one.trans hC)) hp
  refine ContinuousLinearMap.opNorm_le_bound _ hb (fun x => max_le ?_ ?_)
  · refine ((F _).le_opNorm x.1).trans (mul_le_mul ?_ (le_max_left ..) (norm_nonneg _) hb)
    exact (hc hν hq ht htT).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp)
  · refine ((G _).le_opNorm x.2).trans (mul_le_mul ?_ (le_max_right ..) (norm_nonneg _) hb)
    exact (hd hν hq ht htT).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)

end

open Analysis.Volterra

section

/-! ## The shifted equation

The applications here are:

* `X` = L∞ of complex velocities, `Y` = L∞ of complex tensors;
* `X` = L⁴ velocities, `Y` = L² tensors;
* `X` = L² × L⁸ velocities, `Y` = L^(8/5) × L⁴ tensors.

The quadratic `Q` is built from tensor product; the shifted operators
`H` and `S` are built from (complex-shifted) heat and Stokes.
-/

structure Equation (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  H : ℂ × C3 → X →L[ℂ] X
  S : ℂ × C3 → Y →L[ℂ] X
  Q : X →L[ℂ] X →L[ℂ] Y

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def free (H : ℂ × C3 → X →L[ℂ] X) (ν T : ℝ) (q : Params) (t : ℝ) : X →L[ℂ] X :=
  if t = 0 then ContinuousLinearMap.id _ _ else H (step ν T q t)

def op (S : ℂ × C3 → Y →L[ℂ] X) (ν c T : ℝ) (q : Params) (t : ℝ) : Y →L[ℂ] X :=
  (q.1 * (-c : ℂ)) • S (step ν T q t)

namespace Equation

variable (E : Equation X Y)

def N (_ : ℝ) (x : X) : Y := E.Q x x
def v (ν T : ℝ) (q : Params) (f : X) (t : ℝ) : X := free E.H ν T q t f

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

def K (ν c T : ℝ) (q : Params) (t s : ℝ) : Y →L[ℝ] X :=
  (op E.S ν c T q (t - s)).restrictScalars ℝ

def path (ν c T : ℝ) (q : Params) (f : X) : ℝ → X :=
  sol 0 (E.K ν c T q) E.N (E.v ν T q f)

def eval (ν c T : ℝ) (q : Params) (f : X) : X :=
  E.path ν c T q f T

/-- Short-time estimates at given viscosity `ν`, nonlinearity coefficient
`c`, time `T`, kernel order `p`, shift `q` and initial data `f`.
`δ` controls the small-data regime, `C` controls the output. -/
structure ShortAt (ν c T p δ C : ℝ) (q : Params) (f : X) : Prop where
  holo : DifferentiableAt ℂ (fun z => E.eval ν c T z.1 z.2) (q, f)
  eq_of_formula {u}
    (hu : Formula T u (fun t => free E.H ν T q t f)
      (fun t s => op E.S ν c T q (t - s) (E.Q (u s) (u s)))) :
    E.eval ν c T q f = u T
  bound : ‖E.eval ν c T q f‖ ≤ C * ‖f‖
  dwell : ‖E.eval ν c T q f - free E.H ν T q T f‖ ≤ C * ‖f‖ ^ 2 * T ^ (p + 1)
  lip {g} (hg : T ^ (p + 1) * ‖g‖ < δ) :
    ‖E.eval ν c T q f - E.eval ν c T q g‖ ≤ C * ‖f - g‖

def Short (ν c T p δ C : ℝ) : Prop :=
  ∀ ⦃q⦄, q ∈ domain T → ∀ ⦃f⦄, T ^ (p + 1) * ‖f‖ < δ → E.ShortAt ν c T p δ C q f

variable {E} {a p ν c T δ A M : ℝ}

theorem exists_time (hp : -1 < p) (B : ℝ) (hδ : 0 < δ) (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T, t ^ (p + 1) * B < δ := by
  have hp' := neg_lt_iff_pos_add.mp hp
  have hc : Continuous (fun t : ℝ => t ^ (p + 1) * B) := by fun_prop (disch := positivity)
  have he : (0 : ℝ) ^ (p + 1) * B < δ := by simpa [hp'.ne']
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hT)).and
    (hc.continuousWithinAt.eventually (gt_mem_nhds he))).exists

theorem ShortAt.holo_space {C z f} (hs : E.ShortAt ν c T p δ C (1, z) f) :
    DifferentiableAt ℂ (fun z => E.eval ν c T (1, z) f) z :=
  diff_comp (show DifferentiableAt ℂ (fun z => (((1, z) : Params), f)) z by fun_prop)
    hs.holo

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem free_bound (ha : 0 < a) (hH : Bounds a 0 E.H) :
    ∃ A > 0, ∀ {ν T}, a ≤ ν → ∀ {q}, q ∈ domain T → ∀ f,
      Traj 0 T (E.v ν T q f) ∧ Bound 0 T (A * ‖f‖) (E.v ν T q f) := by
  obtain ⟨A, hA, hb⟩ := hH.bound
  refine ⟨A, zero_lt_one.trans_le hA, ?_⟩
  intro ν T hν q hq f
  have hB : Bound 0 T (A * ‖f‖) (E.v ν T q f) := by
    intro t ht
    unfold v free
    rcases ht.1.eq_or_lt with h|h
    · rw [ite_eq_left h.symm, ContinuousLinearMap.id_apply]
      exact le_mul_of_one_le_left (norm_nonneg _) hA
    rw [ite_eq_right h.ne']
    have := hb hν hq h ht.2
    rw [Real.rpow_zero, mul_one] at this
    exact ((E.H _).le_opNorm f).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))
  refine ⟨⟨?_, _, hB⟩, hB⟩
  have hc : ContinuousOn (fun t => E.H (step ν T q t) f) (Ioc 0 T) := by
    intro t ht
    have h := (hH.diff (step_pos (ha.trans_le hν) hq ht.1) f).continuousAt
    exact (h.comp (f := fun t => (_, f))
      ((step_cont ..).prodMk continuous_const).continuousAt).continuousWithinAt
  exact hc.congr fun t ht => by rw [v, free, ite_eq_right ht.1.ne']

theorem kernelOn (ha : 0 < a) (hp : -1 < p) (hS : Bounds a p E.S) (b : ℝ) :
    ∃ M, ∀ {ν c T}, a ≤ ν → |c| ≤ b → ∀ {q}, q ∈ domain T →
      KernelOn 0 T M p (E.K ν c T q) := by
  obtain ⟨C, hC, hb⟩ := hS.bound
  refine ⟨2 * b * C, ?_⟩
  intro ν c T hν hc q hq
  have := (abs_nonneg c).trans hc
  refine ⟨mul_nonneg (by positivity) (zero_le_one.trans hC), hp, ?_, ?_⟩
  · intro t s hs hst ht
    rw [K, ContinuousLinearMap.norm_restrictScalars, op, norm_smul,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc (2 * b)]
    exact mul_le_mul (mul_le_mul (dilation_norm hq) hc (abs_nonneg _) (by norm_num))
      (hb hν hq (sub_pos.mpr hst) ((sub_le_self _ hs).trans ht)) (norm_nonneg _) (by positivity)
  intro y z hz
  have hg : ContinuousAt (fun z : ℝ × ℝ => (step ν T q (z.1 - z.2), y)) z :=
    (((step_cont ..).comp (continuous_fst.sub continuous_snd)).prodMk
      continuous_const).continuousAt
  have h := (hS.diff (step_pos (ha.trans_le hν) hq (sub_pos.mpr hz.2.1)) y).continuousAt
  have hs := (h.comp (f := fun z : ℝ × ℝ => (step ν T q (z.1 - z.2), y)) hg : _)
  exact (hs.const_smul (q.1 * (-c : ℂ))).continuousWithinAt

variable [CompleteSpace X]

/-- Given a solution to the integral equation (e.g. from real shifts),
the shifted solution map recovers it and is jointly smooth and holomorphic
at these parameters. No smallness condition is needed. -/
theorem regular_path (ha : 0 < a) (hp : -1 < p) (hH : Bounds a 0 E.H) (hS : Bounds a p E.S)
    (hn : a ≤ ν) {q} (hq : q ∈ domain T) {f u}
    (hu : Formula T u (E.v ν T q f) (fun t s => E.K ν c T q t s (E.N s (u s)))) :
    EqOn (E.path ν c T q f) u (Icc 0 T) ∧
    ∃ B, ∀ᶠ w in 𝓝 (q, f), ∀ t ∈ Icc 0 T, ‖E.path ν c T w.1 w.2 t‖ ≤ B ∧
      ContDiffAt ℂ ∞ (fun z => E.path ν c T z.1 z.2 t) w := by
  obtain ⟨A, hA, hv⟩ := free_bound ha hH
  obtain ⟨M, hK⟩ := kernelOn ha hp hS |c|
  obtain ⟨B, hb⟩ := exists_gt ‖f‖
  have ho : IsOpen (domain T ×ˢ {g : X | ‖g‖ < B}) :=
    (isOpen_domain T).prod (isOpen_lt continuous_norm continuous_const)
  have hν := ha.trans_le hn
  have hN := quadraticOn 0 T E.Q
  have hk {q} (hq : q ∈ domain T) := hK hn le_rfl hq
  have hs := hu.solves (hk hq) hN (hv hn hq f).1
  have he := hs.eq_solution (hk hq) hN
  refine ⟨he.symm, ?_⟩
  refine (fun spec => ?_) (fun z => smooth_selector (z := z)
    (C := A * B) (K := fun w : Params × X => E.K ν c T w.1)
    (N := fun _ => E.N) (v := fun z => E.v ν T z.1 z.2) (u := fun z => E.path ν c T z.1 z.2)
    ho (fun z h => hk h.1) ?_ (fun z h => (hv hn h.1 _).1) ?_ ?_ ?_
    (fun z hz ⟨w, hw⟩ => hw.congr (hw.eq_solution (hk hz.1) hN).symm))
  · obtain ⟨D, hD⟩ := (spec (q, f) ⟨hq, hb⟩ (hs.congr he.symm)).2
    refine ⟨D, ?_⟩
    filter_upwards [ho.mem_nhds ⟨hq, hb⟩, hD] with w hw h t ht
    exact ⟨h.2 ht, (spec w hw h.1).1 t ht⟩
  · exact fun _ h => ⟨_, fun _ _ => quadraticBall _ _ E.Q h⟩
  · exact fun z h => (hv hn h.1 _).2.weaken (mul_le_mul_of_nonneg_left (le_of_lt h.2) hA.le)
  · intro t s _ hst _ z hz
    have h₁ : DifferentiableAt ℂ
        (fun z => (step ν T z.1.1 (t - s), E.Q z.2 z.2)) z := by
      have hd : DifferentiableAt ℂ (fun z => z.1.1) z := by fun_prop
      have hd' := diff_comp hd (step_diff ν T (t - s) _)
      refine hd'.prodMk ?_
      fun_prop
    have h₂ := diff_comp h₁ (hS.diff (step_pos hν hz.1.1 (sub_pos.mpr hst)) _)
    have h₃ : DifferentiableAt ℂ (fun z => z.1.1.1 * (-c : ℂ)) z := by fun_prop
    exact (h₃.smul h₂).differentiableWithinAt
  · intro t ht z hz
    unfold v free
    split
    · exact differentiableAt_snd.differentiableWithinAt
    rename_i ht0
    have hp := step_pos hν hz.1 (ht.1.lt_of_ne (Ne.symm ht0))
    have h₁ : DifferentiableAt ℂ (fun z => (step ν T z.1 t, z.2)) z :=
      (diff_comp differentiableAt_fst (step_diff ν T t _)).prodMk differentiableAt_snd
    exact (diff_comp h₁ (hH.diff hp _)).differentiableWithinAt

theorem regular (ha : 0 < a) (hp : -1 < p) (hH : Bounds a 0 E.H) (hS : Bounds a p E.S)
    (hn : a ≤ ν) (hT : 0 < T) {q} (hq : q ∈ domain T) {f u}
    (hu : Formula T u (E.v ν T q f) (fun t s => E.K ν c T q t s (E.N s (u s)))) :
    E.eval ν c T q f = u T ∧
    ContDiffAt ℂ ∞ (fun z => E.eval ν c T z.1 z.2) (q, f) := by
  obtain ⟨he, _, h⟩ := regular_path ha hp hH hS hn hq hu
  exact ⟨he ⟨hT.le, le_rfl⟩, (h.self_of_nhds T ⟨hT.le, le_rfl⟩).2⟩

omit [CompleteSpace X] [NormedSpace ℝ X] in
private theorem scaled_lip {d B : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hB : 0 ≤ B)
    {F : X → X} (hf : ∀ x, d * ‖x‖ < δ → DifferentiableAt ℂ F x ∧ ‖F x‖ ≤ B * ‖x‖)
    {x y : X} (hx : d * ‖x‖ < δ / 3) (hy : d * ‖y‖ < δ / 3) :
    ‖F x - F y‖ ≤ 3 * B * ‖x - y‖ := by
  let r := δ / 3 / d
  have hr : 0 < r := by unfold r; positivity
  have hy' : ‖y‖ < r := (lt_div_iff₀' hd).mpr hy
  have hx' : x ∈ Metric.ball y (r + r) :=
    (dist_le_norm_add_norm x y).trans_lt (add_lt_add ((lt_div_iff₀' hd).mpr hx) hy')
  have h (z : X) (hz : z ∈ Metric.ball y (r + r)) :
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ B * (3 * r) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hn : ‖z‖ < 3 * r := (norm_le_norm_sub_add z y).trans_lt <|
      (add_lt_add hz hy').trans_eq (by ring)
    rw [show 3 * r = δ / d by unfold r; ring] at hn ⊢
    obtain ⟨hd, hb⟩ := hf z ((lt_div_iff₀' hd).mp hn)
    exact ⟨hd, hb.trans (mul_le_mul_of_nonneg_left hn.le hB)⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  refine (Holo.dist_le (add_pos hr hr)
    (fun z hz => (h z hz).1.differentiableWithinAt) (fun z hz => (h z hz).2) hx').trans_eq ?_
  rw [show 2 * (B * (3 * r)) / (r + r) = 3 * B by field_simp; ring]

/-- Uniform short-time estimates for the complex-shifted solution map. -/
theorem short (E : Equation X Y)
    (ha : 0 < a) (hp : -1 < p) (hH : Bounds a 0 E.H) (hS : Bounds a p E.S) (b : ℝ) :
    ∃ δ > 0, ∃ C > 0, ∀ {ν c T}, a ≤ ν → |c| ≤ b → 0 < T →
      E.Short ν c T p δ C := by
  obtain ⟨A, hA, hv⟩ := free_bound ha hH
  obtain ⟨M, hK⟩ := kernelOn ha hp hS b
  let D := M * ‖E.Q‖
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_cost A D p
  let C₀ := D / (p + 1) * (2 * A) ^ 2
  let C := max (3 * (2 * A)) C₀
  have hC : 3 * (2 * A) ≤ C := le_max_left ..
  refine ⟨δ / 3, by positivity, C, lt_of_lt_of_le (by positivity) hC, ?_⟩
  intro ν c T hn hc hT
  have hk (q) (hq : q ∈ domain T) := hK hn hc hq
  have hv' (q) (hq : q ∈ domain T) := hv hn hq
  have he (q) (hq : q ∈ domain T) (f : X) (hf : T ^ (p + 1) * ‖f‖ < δ) :=
    quad_short E.Q (hk q hq) hT.le (hv' q hq f).1 (hv' q hq f).2
      (hsmall hT.le (norm_nonneg _) hf.le)
  have ht : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  intro q hq
  have hd := fun {f} (hf : T ^ (p + 1) * ‖f‖ < δ) =>
    (regular ha hp hH hS hn hT hq ((he q hq f hf).1.formula (hk q hq)
      (quadraticOn _ _ E.Q))).2.differentiableAt (by simp)
  have hb {f} (hf : T ^ (p + 1) * ‖f‖ < δ) : ‖E.eval ν c T q f‖ ≤ 2 * A * ‖f‖ := by
    rw [mul_assoc]
    exact (he q hq f hf).2.1 ht
  intro f hf
  have hf' := hf.trans (div_lt_self hδ (by norm_num))
  obtain ⟨hs, -, hdwell⟩ := he q hq f hf'
  refine ⟨hd hf', fun hu => hs.unique_formula (hk q hq) (quadraticOn _ _ E.Q) hu ht,
    (hb hf').trans (mul_le_mul_of_nonneg_right ((by linarith : 2 * A ≤ C)) (norm_nonneg _)),
    (hdwell ht).trans ?_, ?_⟩
  · calc
      _ = C₀ * ‖f‖ ^ 2 * T ^ (p + 1) := by unfold cost C₀ D; ring
      _ ≤ _ := by
        have : C₀ ≤ C := le_max_right ..
        gcongr
  · intro g hg
    refine (scaled_lip (by positivity) hδ (by positivity : 0 ≤ 2 * A)
      (F := E.eval ν c T q) ?_ hf hg).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
    intro x hx
    have hh := diff_comp (show DifferentiableAt ℂ (fun x => (q, x)) x by fun_prop) (hd hx)
    exact ⟨hh, hb hx⟩

end Equation
end

/-! ## Components in Lebesgue spaces -/

section

variable {𝕜 : Type} [RCLike 𝕜] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

local notation "X" => V 3 𝕜

/-- Free evolution for real times in the velocity space. -/
def linear (t : ℝ) : Leb p X →L[𝕜] Leb p X :=
  heatLp p p (t : 𝕜)

def term (r : ℝ≥0∞) [Fact (1 ≤ r)] (ν c t : ℝ) (u : Leb p X) (v : Leb q X) : Leb p X :=
  (-c) • stokesLp r p ((ν * t : ℝ) : 𝕜) (outerLp p q r 𝕜 u v)

/-- A component of the integral formula in Lᵖ. Here `v` plays the role
of a second copy of the velocity in Lᑫ; the product is read in Lʳ. -/
def LpFormula (r : ℝ≥0∞) [Fact (1 ≤ r)] (ν c T : ℝ)
    (f : Leb p X) (u : ℝ → Leb p X) (v : ℝ → Leb q X) : Prop :=
  Formula T u (fun t => linear (ν * t) f) (fun t s => term r ν c (t - s) (u s) (v s))

theorem linear_zero (f : Leb p X) : linear 0 f = f := by
  rw [linear, RCLike.ofReal_zero, heatLp_zero]
  rfl

theorem linear_le {t : ℝ} (ht : 0 ≤ t) (f : Leb p X) :
    ‖linear t f‖ ≤ ‖f‖ := by
  unfold linear
  have h := norm_heatLp_real_le (d := 3) (𝕜 := 𝕜) (E := X) p ht
  exact ((heatLp p p (t : 𝕜)).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) h)

variable (𝕜 p) in
theorem stokes_le {ν : ℝ} (hν : 0 < ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ {t : ℝ}, 0 < t →
      ‖stokesLp p p ((ν * t : ℝ) : 𝕜)‖ ≤ M * t ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := norm_stokesLp_le (𝕜 := 𝕜) (le_refl p) 1
  refine ⟨C * ν ^ (-1 / 2 : ℝ), by positivity, ?_⟩
  intro t ht
  have hz : 0 < RCLike.re ((ν * t : ℝ) : 𝕜) := by rw [RCLike.ofReal_re]; positivity
  refine (h hz (KernelOperators.sector_ofReal (mul_pos hν ht).le)).trans ?_
  rw [heatGain_self, RCLike.ofReal_re, Real.mul_rpow hν.le ht.le,
    zero_sub, neg_div, mul_assoc]

end

/-! ## The trace for real parameters -/

/-- Real shift parameters. -/
def real (l : ℝ) (b : R3) : Params := (l, ofRealVec ℂ b)

def displ (T : ℝ) (b : R3) (t : ℝ) : R3 := (t / T) • b

variable {T ν c l t : ℝ}

theorem step_real (ν T l : ℝ) (b : R3) (t : ℝ) :
    step ν T (real l b) t = (↑(ν * (l * t)), ofRealVec ℂ (displ T b t)) := by
  simp [step, real, displ]

theorem displ_sub (T : ℝ) (b : R3) (t s : ℝ) :
    displ T b (t - s) = displ T b t - displ T b s := by
  rw [displ, sub_div, sub_smul]
  rfl

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

theorem tendsto_add (a : R3) :
    Tendsto (· + a) (ae volume) (ae volume) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.tendsto_ae

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem tr_zero (f : Leb p E) : translateLp ℂ 0 f = f :=
  Lp.ext (by simpa using translateLp_ae ℂ 0 f)

theorem tr_add (a b : R3) (f : Leb p E) :
    translateLp ℂ a (translateLp ℂ b f) = translateLp ℂ (a + b) f := by
  apply Lp.ext
  refine (translateLp_ae ..).trans (EventuallyEq.trans ?_ (translateLp_ae ..).symm)
  simpa only [Function.comp_def, add_assoc] using
    (translateLp_ae ℂ b f).comp_tendsto (tendsto_add a)

end

theorem outer_tr (h : p⁻¹ + q⁻¹ = r⁻¹) (a : R3) (f : Leb p C3) (g : Leb q C3) :
    outerLp p q r ℂ (translateLp ℂ a f) (translateLp ℂ a g) =
    translateLp ℂ a (outerLp p q r ℂ f g) := by
  apply Lp.ext
  refine (outerLp_ae h ..).trans (EventuallyEq.trans ?_ (translateLp_ae ..).symm)
  have h' := (outerLp_ae h f g).comp_tendsto (tendsto_add a)
  filter_upwards [translateLp_ae ℂ a f, translateLp_ae ℂ a g, h'] with x hf hg hx
  rw [hf, hg]
  exact hx.symm

/-- Transformed path. -/
def along (T l : ℝ) (b : R3) (u : ℝ → Leb p C3) (t : ℝ) : Leb p C3 :=
  translateLp ℂ (displ T b t) (u (l * t))

theorem along_end (hT : 0 < T) (l : ℝ) (b : R3) (u : ℝ → Leb p C3) :
    along T l b u T = translateLp ℂ b (u (l * T)) := by
  rw [along, displ, div_self hT.ne', one_smul]

private theorem op_apply {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (F : ℂ × C3 → Y →L[ℂ] X) (A : X →ₗᵢ[ℂ] X) {b x y}
    (h : F (step ν T (real l b) t) y = A x) :
    op F ν c T (real l b) t y = A (l • (-c) • x) := by
  rw [op, smul_apply, h, smul_smul, ← map_smul]
  have e : (real l b).1 * (-c : ℂ) = ↑(l * -c) := by simp [real]
  rw [e]
  exact congrArg _ (IsScalarTower.algebraMap_smul ℂ (l * -c) _)

section

theorem free_real (hν : 0 < ν) (hl : 0 < l) (b : R3) (ht : 0 ≤ t) (f : Leb p C3) :
    free (Function.uncurry (heatShiftLp p p)) ν T (real l b) t f =
    translateLp ℂ (displ T b t) (linear (ν * (l * t)) f) := by
  unfold free
  split
  · subst t
    rw [ContinuousLinearMap.id_apply, displ, zero_div, zero_smul, tr_zero,
      mul_zero, mul_zero, linear_zero]
  rename_i h
  have : 0 < t := ht.lt_of_ne (Ne.symm h)
  rewrite [step_real]
  unfold linear
  exact heatShiftLp_real le_rfl (by simpa using mul_pos hν (mul_pos hl this))
    _ (fun _ => rfl) f

local notation "S" => Function.uncurry (stokesShiftLp r p)

theorem stokes_real (hr : r ≤ p) (hν : 0 < ν) (hl : 0 < l) (b : R3)
    {s} (hst : s < t) (G : Leb r (Mat 3 3 ℂ)) :
    S (step ν T (real l b) (t - s)) (translateLp ℂ (displ T b s) G) =
    translateLp ℂ (displ T b t) (stokesLp r p ((ν * (l * t - l * s) : ℝ) : ℂ) G) := by
  have hz := mul_pos hν (mul_pos hl (sub_pos.mpr hst))
  rewrite [step_real, Function.uncurry_apply_pair, ← mul_sub]
  have hreal := stokesShiftLp_real hr (z := ↑(ν * (l * (t - s)))) (by simpa)
    (displ T b (t - s)) (b := ofRealVec ℂ (displ T b (t - s))) (fun _ => rfl)
  refine (hreal _).trans ((congrArg _ (stokesLp_translate hr (by simpa) _ G)).trans
    ((tr_add ..).trans ?_))
  rw [displ_sub, sub_add_cancel]

theorem op_real (h : p⁻¹ + q⁻¹ = r⁻¹) (hr : r ≤ p)
    (hν : 0 < ν) (hl : 0 < l) (b : R3) {s} (hst : s < t)
    (f : Leb p C3) (g : Leb q C3) :
    op S ν c T (real l b) (t - s)
      (outerLp p q r ℂ (translateLp ℂ (displ T b s) f) (translateLp ℂ (displ T b s) g)) =
    translateLp ℂ (displ T b t) (l • term r ν c (l * t - l * s) f g) := by
  rewrite [outer_tr h]
  unfold term
  exact op_apply _ _ (stokes_real hr hν hl b hst _)

theorem LpFormula.shift {f : Leb p C3} {u : ℝ → Leb p C3} {v : ℝ → Leb q C3}
    (hu : LpFormula r ν c (l * T) f u v) (h : p⁻¹ + q⁻¹ = r⁻¹) (hr : r ≤ p)
    (hν : 0 < ν) (hl : 0 < l) (b : R3) :
    Formula T (along T l b u)
      (fun t => free (Function.uncurry (heatShiftLp p p)) ν T (real l b) t f)
      (fun t s => op S ν c T (real l b) (t - s)
        (outerLp p q r ℂ (along T l b u s) (along T l b v s))) := by
  let A (t : ℝ) : Leb p C3 →L[ℝ] Leb p C3 :=
    ((translateLp ℂ (displ T b t)).toContinuousLinearMap).restrictScalars ℝ
  have hA : Bound 0 T 1 A := fun t _ =>
    (A t).opNorm_le_bound zero_le_one fun f =>
      ((translateLp ℂ (displ T b t)).norm_map f).trans_le (one_mul _).ge
  unfold LpFormula at hu
  refine ((hu.scale hl).move A hA).congr ?_ ?_
  · exact fun t ht => (free_real hν hl b ht.1 f).symm
  · exact fun t ht s hs => (op_real h hr hν hl b hs.2 (u (l * s)) (v (l * s))).symm

end

/-! ## Spatial regularization; a single Lᵖ space -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphic extension of spatial translations into complex shifts. -/
structure Extension (R : ℝ) (u : Leb p E) (F : C3 → Leb p E) : Prop where
  holo {z} : ‖z‖ < R → DifferentiableAt ℂ F z
  trace (x : R3) : ‖x‖ < R → F (ofRealVec ℂ x) = translateLp ℂ x u

theorem Extension.sub {R} {u v : Leb p E} {F G : C3 → Leb p E} (h : Extension R u F)
    (g : Extension R v G) :
    Extension R (u - v) (F - G) :=
  ⟨fun hz => (h.holo hz).sub (g.holo hz), fun x hx => by
    rw [Pi.sub_apply, h.trace x hx, g.trace x hx, map_sub]⟩

end

theorem one_real {b : R3} (hb : ‖b‖ < √t) :
    real 1 b ∈ domain t := by
  rw [real, Complex.ofReal_one]
  exact one_mem (by simpa)

/-- Shifted equation with velocities in a single Lᵖ space (tensor in Lʳ). -/
def single (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] :
    Equation (Leb p C3) (Leb r (Mat 3 3 ℂ)) where
  H := Function.uncurry (heatShiftLp p p)
  S := Function.uncurry (stokesShiftLp r p)
  Q := outerLp p p r ℂ

variable {s δ C : ℝ}

theorem single_short (hν : 0 < ν) (hr : r ≤ p)
    (he : heatGain 3 r p - 1 / 2 = s) (hs : s ≤ 0) (hs' : -1 < s) (c : ℝ) :
    ∃ δ > 0, ∃ C > 0, ∀ t > 0, (single p r).Short ν c t s δ C :=
  let ⟨_, hδ, _, hC, h⟩ := (single p r).short hν hs' (bounds_heat hν p)
    (bounds_stokes hν hr he hs) |c|
  ⟨_, hδ, _, hC, fun _ ht => h le_rfl le_rfl ht⟩

theorem single_extension (h : p⁻¹ + p⁻¹ = r⁻¹) (hr : r ≤ p) (hν : 0 < ν)
    (ht : 0 < t) (hs : (single p r).Short ν c t s δ C)
    {f : Leb p C3} {u : ℝ → Leb p C3} (hf : t ^ (s + 1) * ‖f‖ < δ)
    (hu : LpFormula r ν c t f u u) :
    Extension √t (u t) (fun z => (single p r).eval ν c t (1, z) f) := by
  refine ⟨fun hz => (hs (one_mem hz) hf).holo_space, ?_⟩
  intro x hx
  have hu' : LpFormula r ν c (1 * t) f u u := (one_mul t).symm ▸ hu
  simpa only [real, Complex.ofReal_one, one_mul] using
    ((hs (one_real hx) hf).eq_of_formula (hu'.shift h hr hν one_pos x)).trans (along_end ht ..)

end Shift
end AnalyticTranslation

end

end OAI.MathematicalPhysics.NavierStokes
