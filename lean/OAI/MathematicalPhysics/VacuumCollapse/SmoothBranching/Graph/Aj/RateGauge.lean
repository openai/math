module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Gain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphere

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient.Ambient
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Rate gauges

The instantaneous rate adjusts under a positive change of units.
We record:

* `gain_rate`, the corresponding change of the integrated multiplier;
* `meanGauge`, a gauge realizing as instantaneous rate the past average
  over a fixed-length window (periodic sphere case); hence
* `strictGauge`, an adjustment to strictly signed instantaneous rate.

In particular this applies in Ak3 tracking on the strictly bunched
part of a path.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

local notation "Q" => ℝ × V 3

variable {B : Q → V 3} {a : Q → ℝ}

private def path (B : Q → V 3) (t : ℝ) (x : V 3) (u : ℝ) : Q :=
  (u, (odeC B).flow t x u)

private lemma path_self (t x) : path B t x t = (t, x) :=
  Prod.ext rfl (Evolution.flow_self ..)

section
variable {n : ℕ∞ω} (hB : SphereField.Good B n univ) {x : V 3}
include hB

private lemma rad_path (t) (hx : rad x = 1) (u) : rad (path B t x u).2 = 1 :=
  hB.rad_flow (mem_univ _) (mem_univ _) hx

private lemma deriv_path (t) (hx : rad x = 1) (u) :
    HasDerivAt (path B t x) (1, B (path B t x u)) u :=
  (hasDerivAt_id' _).prodMk ((odeC_good B).hasDerivAt
    (hB.lives (mem_univ _) (mem_univ _) hx))

private lemma continuous_path (t) (hx : rad x = 1) {f : Q → ℝ}
    (hf : ∀ q : Q, rad q.2 = 1 → ContinuousAt f q) :
    Continuous (f ∘ path B t x) :=
  continuous_iff_continuousAt.mpr fun u =>
    (hf _ (rad_path hB t hx u)).comp (deriv_path hB t hx u).continuousAt

private lemma cd_path (p : Q × ℝ) (hp : rad p.1.2 = 1) :
    ContDiffAt ℝ n (fun r : Q × ℝ => path B r.1.1 r.1.2 r.2) p := by
  have df := (odeC_good B).contDiffAt_flowMap
    (hB.lives (mem_univ p.1.1) (mem_univ p.2) hp)
    hB.one_le ((hB.le_infty.trans_lt (by decide)).ne)
    (fun u _ => hB.cd (mem_univ _) (rad_path hB p.1.1 hp u))
  exact contDiffAt_snd.prodMk
    (df.comp p (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)))

end

/-- Logarithmic change in gain is minus logarithmic change in units. -/
public lemma integral_rate (hB : SphereField.Good B 1 univ)
    (ha : ∀ q : Q, rad q.2 = 1 → ContinuousAt a q)
    {L : Q → ℝ} (hl : ∀ q : Q, rad q.2 = 1 → ContDiffAt ℝ 1 L q)
    (hp : ∀ q : Q, rad q.2 = 1 → 0 < L q)
    (s t : ℝ) {x : V 3} (hx : rad x = 1) :
    (∫ u in s..t, rate B a L (u, (odeC B).flow t x u)) =
      (∫ u in s..t, a (u, (odeC B).flow t x u)) -
        (Real.log (L (t, x)) - Real.log (L (s, (odeC B).flow t x s))) := by
  let c (q : Q) := fderiv ℝ L q (1, B q) / L q
  have cc (q : Q) (hq : rad q.2 = 1) : ContinuousAt c q :=
    (((hl q hq).continuousAt_fderiv (by decide)).clm_apply
      (continuousAt_const.prodMk (hB.cd (mem_univ _) hq).continuousAt)).div
      (hl q hq).continuousAt (hp q hq).ne'
  have d (u) : HasDerivAt (fun v => Real.log (L (path B t x v))) (c (path B t x u)) u := by
    have r := rad_path hB t hx u
    exact (((hl _ r).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u
      (deriv_path hB t hx u)).log (hp _ r).ne'
  have ic : IntervalIntegrable (fun u => c (path B t x u)) volume s t :=
    (continuous_path hB t hx cc).intervalIntegrable s t
  have ia : IntervalIntegrable (fun u => a (path B t x u)) volume s t :=
    (continuous_path hB t hx ha).intervalIntegrable s t
  change (∫ u in s..t, a (path B t x u) - c (path B t x u)) = _
  rw [intervalIntegral.integral_sub ia ic,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u) ic, path_self]
  rfl

public lemma gain_rate (hB : SphereField.Good B 1 univ)
    (ha : ∀ q : Q, rad q.2 = 1 → ContinuousAt a q)
    {L : Q → ℝ} (hl : ∀ q : Q, rad q.2 = 1 → ContDiffAt ℝ 1 L q)
    (hp : ∀ q : Q, rad q.2 = 1 → 0 < L q)
    (s t : ℝ) {x : V 3} (hx : rad x = 1) :
    gain B (rate B a L) s t x = gain B a s t x * L (s, (odeC B).flow t x s) / L (t, x) := by
  rw [gain, integral_rate hB ha hl hp s t hx, Real.exp_sub, Real.exp_sub,
    Real.exp_log (hp (t, x) hx), Real.exp_log (hp (s, _) (rad_path hB t hx s)),
    div_div_eq_mul_div]
  rfl

/-! ## Triangular adjustment

For window length T, want d(log L) = a - (past T mean of a).
Use convolution with one-sided triangular kernel along flow.
-/

namespace Mean
open Extensions
open scoped RealArith

open intervalIntegral

lemma deriv_window {f : ℝ → ℝ} (hf : Continuous f) (T t : ℝ) :
    HasDerivAt (fun s => ∫ u in s - T..s, f u) (f t - f (t - T)) t := by
  have e : (fun s => ∫ u in s - T..s, f u) =
      (fun s => (∫ u in (0 : ℝ)..s, f u) - ∫ u in (0 : ℝ)..s - T, f u) := by
    funext s
    rw [eq_sub_iff_add_eq, add_comm, integral_add_adjacent_intervals
      (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]
  rw [e]
  refine (hf.integral_hasStrictDerivAt 0 t).hasDerivAt.sub ?_
  simpa only [mul_one] using!
    (hf.integral_hasStrictDerivAt 0 (t - T)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const T)

lemma deriv_triangle {f : ℝ → ℝ} (hf : Continuous f) (T t : ℝ) :
    HasDerivAt (fun s => ∫ u in s - T..s, (u - (s - T)) * f u)
      (T * f t - ∫ u in t - T..t, f u) t := by
  have h : Continuous (fun u => u * f u) := continuous_id.mul hf
  have e : (fun s => ∫ u in s - T..s, (u - (s - T)) * f u) =
      (fun s => (∫ u in s - T..s, u * f u) - (s - T) * ∫ u in s - T..s, f u) := by
    funext s
    have g : Continuous (fun u => (s - T) * f u) := continuous_const.mul hf
    simp_rw [sub_mul (_ : ℝ) (s - T)]
    rw [integral_sub (h.intervalIntegrable ..) (g.intervalIntegrable ..),
      intervalIntegral.integral_const_mul]
  rw [e]
  have d := (deriv_window h T t).sub
    (((hasDerivAt_id' t).sub_const T).mul (deriv_window hf T t))
  convert! d using 1
  rarith

variable (B a)

def raw (T : ℝ) (q : Q) : ℝ :=
  (∫ u in q.1 - T..q.1, (u - (q.1 - T)) * a (path B q.1 q.2 u)) / T

def width (T : ℝ) (q : Q) : ℝ := Real.exp (HJ.Ambient.ext (raw B a T) q)

variable {B a} {n : ℕ∞ω} {T P : ℝ}

lemma pos (q) : 0 < width B a T q := Real.exp_pos _

variable (hB : SphereField.Good B n univ)
include hB

lemma period (hp : ∀ t x, B (t + P, x) = B (t, x))
    (hap : ∀ t x, rad x = 1 → a (t + P, x) = a (t, x)) :
    Function.Periodic (width B a T) (P, 0) := by
  rintro ⟨t, x⟩
  rw [Prod.mk_add_mk, add_zero]
  refine congrArg Real.exp (HJ.Ambient.ext_period (fun t x hx => ?_) t x)
  simp only [raw]
  rw [show t + P - T = t - T + P by rarith, ← integral_comp_add_right]
  refine congrArg (· / T) (intervalIntegral.integral_congr fun u _ => ?_)
  simp only [path, odeC_flow_periodic hp,
    hap u _ (hB.rad_flow (mem_univ t) (mem_univ u) hx), add_sub_add_right_eq_sub]

variable (ha : ∀ q : Q, rad q.2 = 1 → ContDiffAt ℝ n a q)
include ha

lemma cd : ContDiff ℝ n (width B a T) := by
  refine (HJ.Ambient.contDiff_ext hB.le_infty (f := raw B a T) ?_).exp
  intro t x hx
  let k (p : Q × ℝ) := (p.2 - (p.1.1 - T)) * a (path B p.1.1 p.1.2 p.2)
  exact (ContDiffAt.integral (x := (t, x)) (r₀ := k) (a₀ := fun q => q.1 - T)
    (contDiffAt_fst.sub contDiffAt_const) contDiffAt_fst
    (fun u _ => (contDiffAt_snd.sub (contDiffAt_fst.fst.sub contDiffAt_const)).mul
      ((ha _ (rad_path hB t hx u)).comp (f := fun r : Q × ℝ => path B r.1.1 r.1.2 r.2)
        ((t, x), u) (cd_path hB ((t, x), u) hx)))
    (hB.le_infty.trans_lt (by decide)).ne).div_const T

lemma identity (ht : T ≠ 0) (t x) (hx : rad x = 1) :
    rate B a (width B a T) (t, x) =
      (∫ u in t - T..t, a (path B t x u)) / T := by
  let L := width B a T
  let p := path B t x
  let f := a ∘ p
  have hf : Continuous f :=
    continuous_path hB t hx fun q hq => (ha q hq).continuousAt
  have eq : (fun s => Real.log (L (p s))) =
      (fun s => (∫ u in s - T..s, (u - (s - T)) * f u) / T) := by
    funext s
    rw [show L (p s) = Real.exp (raw B a T (p s)) from
      congrArg Real.exp (HJ.Ambient.ext_eq (rad_path hB t hx s)), Real.log_exp]
    have live (u) := hB.lives (mem_univ t) (mem_univ u) hx
    simp only [raw, p, path, f, Function.comp_apply,
      (odeC_good B).flow_flow (live s) (live _)]
  have dl : DifferentiableAt ℝ L (p t) :=
    (cd (T := T) hB ha).differentiable (zero_lt_one.trans_le hB.one_le).ne' _
  have d : HasDerivAt (fun s => Real.log (L (p s)))
      (fderiv ℝ L (p t) (1, B (p t)) / L (p t)) t :=
    (dl.hasFDerivAt.comp_hasDerivAt t (deriv_path hB t hx t)).log (pos _).ne'
  rw [eq] at d
  have h := d.unique ((deriv_triangle hf T t).div_const T)
  rw [show (t, x) = p t from (path_self _ _).symm, rate]
  change f t - fderiv ℝ L (p t) (1, B (p t)) / L (p t) = (∫ u in t - T..t, f u) / T
  rw [h, sub_div, mul_div_cancel_left₀ _ ht, sub_sub_cancel]

end Mean

variable {n : ℕ∞ω} {P σ T : ℝ} (hB : SphereField.Good B n univ)
  (hp : ∀ t x, B (t + P, x) = B (t, x))
  (ha : ∀ q : Q, rad q.2 = 1 → ContDiffAt ℝ n a q)
  (hap : ∀ t x, rad x = 1 → a (t + P, x) = a (t, x))
  (ht : 0 < T)
include hB hp ha hap ht

public theorem meanGauge :
    ∃ L, ContDiff ℝ n L ∧ Function.Periodic L (P, 0) ∧ (∀ q, 0 < L q) ∧
    ∀ t x, rad x = 1 → rate B a L (t, x) =
      (∫ u in t - T..t, a (u, (odeC B).flow t x u)) / T :=
  ⟨_, Mean.cd hB ha, Mean.period hB hp hap, Mean.pos, Mean.identity hB ha ht.ne'⟩

public theorem strictGauge
    (hint : ∀ t x, rad x = 1 →
      σ * (∫ u in t - T..t, a (u, (odeC B).flow t x u)) < 0) :
    ∃ L, ContDiff ℝ n L ∧ Function.Periodic L (P, 0) ∧ (∀ q, 0 < L q) ∧
    ∀ q : Q, rad q.2 = 1 → σ * rate B a L q < 0 := by
  obtain ⟨L, cd, per, pos, eq⟩ := meanGauge hB hp ha hap ht
  refine ⟨L, cd, per, pos, ?_⟩
  rintro ⟨t, x⟩ hx
  rw [eq t x hx, ← mul_div_assoc]
  exact div_neg_of_neg_of_pos (hint _ _ hx) ht

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj
