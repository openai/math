module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Frame
public import OAI.Analysis.AsymptoticField.Sequence
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.Analysis.AsymptoticField.Growth

/-!
# Unwinding: setup for direct preparation

We introduce some auxiliary scales and define the large-separation regime
of the proof. We formulate the schedule construction and fix our solutions
and graph variables for right continuous inputs.
Next: `Roadmap.lean`, with the steps in the proof.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer

open Set Filter Analysis.AsymptoticField
open scoped FastVector

/-! ## Scale properties -/

namespace Param

variable (p : Param)

/-- Log amplitude cutoff. -/
def cap : ℝ := p.G ^ (10 : ℝ)

/-- For first variation estimates we work at parameter values 0 and `step true`. -/
def step (b : Bool) : ℝ := if b then p.eps 5 else 0

/-- Magnifying factor for the secant pair: $1/\varepsilon_5$. -/
def factor : ℝ := (p.eps 5)⁻¹

lemma two_κ : 2 ≤ p.κ := p.two_G.trans p.G_κ
lemma two_P : 2 ≤ p.P := p.two_κ.trans p.κ_P
lemma two_Rf : 2 ≤ p.Rf := p.two_P.trans p.P_Rf
lemma two_S : 2 ≤ p.S := p.two_Rf.trans p.Rf_S.le

lemma G_pos : 0 < p.G := lt_of_lt_of_le (by norm_num) p.two_G
lemma κ_pos : 0 < p.κ := lt_of_lt_of_le (by norm_num) p.two_κ
lemma P_pos : 0 < p.P := lt_of_lt_of_le (by norm_num) p.two_P
lemma Rf_pos : 0 < p.Rf := lt_of_lt_of_le (by norm_num) p.two_Rf
lemma A_pos : 0 < p.A := lt_of_lt_of_le (by norm_num) p.one_A
lemma S_pos : 0 < p.S := lt_of_lt_of_le (by norm_num) p.two_S
lemma V_pos : 0 < p.V := lt_of_lt_of_le (by norm_num) p.two_V

lemma R_pos (t : ℝ) : 0 < p.R t := mul_pos p.Rf_pos (Real.exp_pos _)
lemma cap_pos : 0 < p.cap := Real.rpow_pos_of_pos p.G_pos _
lemma eps_pos (a : ℝ) : 0 < p.eps a := Real.exp_pos _

lemma d_pos (f : Fluid) (t : ℝ) : 0 < p.d f t := by
  have := p.R_pos t
  have := p.V_pos
  cases f <;> simp only [d] <;> positivity

lemma nu_range (f : Fluid) : 0 ≤ p.nu f ∧ p.nu f ≤ (p.V^2)⁻¹ := by
  cases f <;> simp only [nu, le_refl, true_and, and_true] <;> positivity

lemma nu_nonneg (f : Fluid) : 0 ≤ p.nu f := (p.nu_range f).1

lemma S_Vi : p.S < p.V ^ (0.68 : ℝ) :=
  p.S_Vpow.trans_lt <| Real.rpow_lt_rpow_of_exponent_lt
    (one_lt_two.trans_le p.two_V) (by norm_num)

lemma gamma_pos : 0 < p.gamma := by
  rw [gamma, ← Real.log_rpow p.V_pos]
  exact sub_pos.mpr (Real.log_lt_log p.Rf_pos (p.Rf_S.trans p.S_Vi))

lemma ts_pos : 0 < p.ts := by
  rw [ts, sub_pos, div_lt_one p.gamma_pos, gamma, ← Real.log_rpow p.V_pos]
  exact sub_lt_sub_right (Real.log_lt_log p.S_pos p.S_Vi) _

lemma ts_lt_one : p.ts < 1 :=
  sub_lt_self _ <| div_pos (sub_pos.mpr (Real.log_lt_log p.Rf_pos p.Rf_S)) p.gamma_pos

lemma start_nonneg (f : Fluid) : 0 ≤ p.start f := by
  cases f
  · exact p.ts_pos.le
  · exact le_rfl

lemma start_lt_one (f : Fluid) : p.start f < 1 := by
  cases f
  · exact p.ts_lt_one
  · exact zero_lt_one

lemma start_mem_I (f : Fluid) : p.start f ∈ p.I f := Set.left_mem_Icc.mpr (p.start_lt_one f).le
lemma one_mem_I (f : Fluid) : 1 ∈ p.I f := Set.right_mem_Icc.mpr (p.start_lt_one f).le

lemma I_subset (f : Fluid) : p.I f ⊆ Set.Icc 0 1 :=
  Set.Icc_subset_Icc_left (p.start_nonneg f)

lemma R_zero : p.R 0 = p.V ^ (0.68 : ℝ) := by
  rw [R, sub_zero, mul_one, gamma, ← Real.log_rpow p.V_pos, Real.exp_sub,
    Real.exp_log (Real.rpow_pos_of_pos p.V_pos _), Real.exp_log p.Rf_pos]
  exact mul_div_cancel₀ _ p.Rf_pos.ne'

lemma R_one : p.R 1 = p.Rf := by simp [R]

lemma R_ts : p.R p.ts = p.S := by
  rw [R, ts, sub_sub_cancel, mul_div_cancel₀ _ p.gamma_pos.ne', Real.exp_sub,
    Real.exp_log p.S_pos, Real.exp_log p.Rf_pos, mul_div_cancel₀ _ p.Rf_pos.ne']

lemma strictAnti_R : StrictAnti p.R := by
  intro s t h
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr <| mul_lt_mul_of_pos_left (sub_lt_sub_left h _) p.gamma_pos)
    p.Rf_pos

lemma Rf_R {t : ℝ} (ht : t ≤ 1) : p.Rf ≤ p.R t :=
  p.R_one ▸ p.strictAnti_R.antitone ht

lemma R_Vi {t : ℝ} (ht : 0 ≤ t) : p.R t ≤ p.V ^ (0.68 : ℝ) :=
  p.R_zero ▸ p.strictAnti_R.antitone ht

lemma R_S {t : ℝ} (ht : p.ts ≤ t) : p.R t ≤ p.S :=
  p.R_ts ▸ p.strictAnti_R.antitone ht

lemma S_R {t : ℝ} (ht : t ≤ p.ts) : p.S ≤ p.R t :=
  p.R_ts ▸ p.strictAnti_R.antitone ht

lemma hasDerivAt_R (t : ℝ) : HasDerivAt p.R (-p.gamma * p.R t) t := by
  unfold R
  convert (((hasDerivAt_id' t).const_sub 1).const_mul p.gamma).exp.const_mul p.Rf using 1
  all_goals first | rfl | ring

@[fun_prop]
lemma continuous_R : Continuous p.R :=
  continuous_iff_continuousAt.mpr fun t => (p.hasDerivAt_R t).continuousAt

@[fun_prop]
lemma continuous_d (f : Fluid) : Continuous (p.d f) := by
  cases f
  · exact continuous_const
  · exact (continuous_const.mul (p.continuous_R.pow 2)).inv₀ fun t =>
      (mul_pos p.V_pos (pow_pos (p.R_pos t) 2)).ne'

lemma eps_lt_one (a : ℝ) : p.eps a < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos p.G_pos _))

lemma geom_pos : 0 < p.geom := Real.rpow_pos_of_pos p.G_pos _
lemma factor_pos : 0 < p.factor := inv_pos.mpr (p.eps_pos _)

lemma step_mem (b : Bool) : p.step b ∈ Icc (-1) 1 := by
  cases b
  · simp [step]
  · exact ⟨(neg_nonpos.mpr zero_le_one).trans (p.eps_pos _).le, (p.eps_lt_one _).le⟩

end Param

/-- Sequence regime used to prove uniform estimates.

`≼` allows sub-power loss relative to an auxiliary scale well below the
final depth R_f. Parameters through `P` are negligible on that scale. They
are still separated as needed for
frequency gaps, exponential errors, and crude solution estimates. We can use
unbounded separation of exponents because we recover the ordinary theorem
by a bad-sequence diagonalization.
-/
structure Scales [Scale] (p : RepresentativeSequence Param) : Prop where
  huge_G (x : ℝ) : Ev i, x ≤ (p i).G
  logV_G (a : ℝ) (ha : 0 < a) : Ev i, Real.log (p i).V ≤ (p i).G ^ a
  G_κ (a : ℝ) (ha : 0 < a) : Ev i, (p i).G ≤ (p i).κ ^ a
  P : (fun i => (p i).P) ≼ 1
  n_Rf (a : ℝ) (ha : 0 < a) : Ev i, Scale.n i ≤ (p i).Rf ^ a
  Rf_S (a : ℝ) (ha : 0 < a) : Ev i, (p i).Rf ≤ (p i).S ^ a
  A_S (a : ℝ) (ha : 0 < a) : Ev i, (p i).A ≤ (p i).S ^ a

namespace SoftCost

variable [Scale] {a b : RepresentativeSequence ℝ} {e : ℝ}

lemma mul (ha : a ≼ 1) (hb : b ≼ 1) : (fun i => a i * b i) ≼ 1 := by
  simpa only [one_mul] using! ha.mul hb

lemma pow (ha : a ≼ 1) (k : ℕ) : (fun i => a i ^ k) ≼ 1 := by
  simpa only [one_pow] using! ha.pow k

lemma abs_le (ha : a ≼ 1) (he : 0 < e) : Ev i, |a i| ≤ scalePower e i :=
  (ha e he).mono fun _ hi => by
    simpa only [Pi.one_apply, abs_one, mul_one, Real.norm_eq_abs] using hi

lemma le (ha : a ≼ 1) (he : 0 < e) : Ev i, a i ≤ scalePower e i :=
  (abs_le ha he).mono fun _ => le_trans (le_abs_self _)

end SoftCost

section
open Lean Meta Qq Mathlib.Meta.Positivity

/-- Positivity extension for the strictly positive scales. -/
@[positivity Param.G _, Param.κ _, Param.P _, Param.Rf _, Param.A _, Param.S _, Param.V _,
  Param.gamma _, Param.R _ _, Param.ts _, Param.d _ _ _, Param.eps _ _, Param.cap _,
  Param.geom _, Param.factor _]
meta def evalScale : PositivityExt where
  eval {_ _} _ po? e :=
    match po? with
    | none => pure .none
    | some _ => do
      let some n := e.getAppFn.constName? | return .none
      unless n.getPrefix == ``Param do return .none
      let pf ← mkAppM (n.appendAfter "_pos") e.getAppArgs
      unless ← isDefEq (← inferType pf) q(0 < $e) do return .none
      return .positive pf

end

/-! ## Schedule and admissibility -/

/-- All we will require of the schedule in the analysis of the fluid. -/
abbrev Schedule.Good (s : Schedule) (p : Param) := s.OK p p.geom ((p.V ^ 2)⁻¹)

/-- Construction of the winding schedule (direct version, a single tube
without spectators; cf. `schedule:joint`). For the proof see `Schedule/`. -/
class ScheduleAPI : Prop where
  exists_schedule (d m : ℝ) :
    ∀ᶠ G in atTop, ∀ p : Param, p.G = G → p.V ≤ G ^ d →
      ∃ s : Schedule, s.OK p p.geom (p.V ^ (-m)) ∧
        s.Good p ∧ s.Harmonic p.geom

export ScheduleAPI (exists_schedule)

/-- Right continuity, the stronger time hypothesis used in most of the proof. -/
abbrev RightReg (d : ℕ) (L : ℝ) (u : Field) := CxRPer d L u

/-- Initial data conditions used for the basic chamber estimates. -/
structure GoodInit (p : Param) (s : Schedule) (f : Fluid) (h : ℕ) (K : ℝ)
    (m₀ : R3 → R3) : Prop where
  per : IsPer s.L m₀
  support : Function.support m₀ ⊆ s.c.inside s.L (p.start f) (p.strip 2)
  curl_support : Function.support (curl m₀) ⊆ s.c.inside s.L (p.start f) (p.strip 2)
  small : ∀ x, ‖m₀ x‖ ≤ K / p.R (p.start f) ^ 2
  curl_small : ∀ x, ‖curl m₀ x‖ ≤ K / p.R (p.start f)
  crude : JetBoundOn (h+83) 1 1 m₀ univ (K / p.eps 1)

/-- An admissible line for the physical estimates: good environment
and modest initial impulses (also for the first variation). -/
structure Line.OK (l : Line) (h : ℕ) (σ K : ℝ) : Prop where
  one : 1 ≤ K
  schedule : l.s.Good l.p
  env : l.env.Good l.p l.s h σ RightReg
  denv : l.denv.Good l.p l.s h σ RightReg
  init (f : Fluid) : GoodInit l.p l.s f h K (l.init f)
  dinit (f : Fluid) : GoodInit l.p l.s f h K (l.dinit f)

/-- Runs in the regime for basic chamber estimates, including estimates
through first variation. -/
structure GoodSeq [Scale] (l : RepresentativeSequence Line) (h : ℕ) (σ : ℝ) : Prop where
  h_ge : 12 ≤ h
  σ_ge : 2 ≤ σ
  scales : Scales (fun i => (l i).p)
  ok : ∃ K : RepresentativeSequence ℝ, K ≼ 1 ∧ Ev i, (l i).OK h σ (K i)

/-- The particular pair for our finite difference estimates. -/
def Line.pair (l : Line) (b : Bool) : Run := l.atPar (l.p.step b)

lemma Line.pair_false (l : Line) : l.pair false = l.toRun := l.atPar_zero

/-! ## Solutions, longitude and graph state

We work with specific solutions. Throughout the estimates we assume
right continuity of the inputs. The longitude is started along with
the fluid (not at some intermediate depth).
-/

namespace Run
variable (r : Run)

/-- Perturbation, counting schedule error. -/
def inc : Field := r.s.h - r.s.H + r.env.w

def ν (f : Fluid) : ℝ → ℝ := fun _ => r.p.nu f

def «ω» (f : Fluid) : Field :=
  chamber r.s.L (r.ν f) (r.ambient f) (fun t => curl (r.source f t)) (r.p.start f)
    (curl (r.init f))

def u (f : Fluid) : Field := fun t => biotSavart r.s.L (r.ω f t)

def vel (f : Fluid) : Field := induced r.s.L (r.ambient f) (r.ω f)

def b (f : Fluid) : Field := r.vel f - r.s.H

def m (f : Fluid) : Field :=
  impulse r.s.L (r.ν f) (r.vel f) (r.source f) (r.p.start f) (r.init f)

/-- Existence through comparison. Unlike `Dynamics.Evolution`, here
and in `Graphed` we use pointwise right derivatives in time. -/
structure Solved (f : Fluid) (h : ℕ) : Prop where
  m_reg : CxPer (h+64 : ℕ) r.s.L (r.m f) (r.p.I f)
  ω_reg : CxPer (h+64 : ℕ) r.s.L (r.ω f) (r.p.I f)
  vel_reg : CxRPer (h+64 : ℕ) r.s.L (r.vel f) (r.p.I f)
  vel_div : ∀ t ∈ r.p.I f, coordDivergence (r.vel f t) = 0
  curl_eq : ∀ t ∈ r.p.I f, curl (r.m f t) = r.ω f t
  initial : r.m f (r.p.start f) = r.init f
  impulse : Impulses (r.ν f) (r.vel f) (r.source f) (r.m f) (r.p.I f)
  vorts : VorticityEquation (r.ν f) (r.vel f) (fun t => curl (r.source f t)) (r.ω f) (r.p.I f)

variable (f : Fluid)

def lonSrc (t : ℝ) : R3 → ℝ :=
  r.s.c.push r.s.L t (fun x => r.p.lonMask x * r.s.c.lonSrc t (r.p.nu f) (r.b f t) x)

/-- Displacement from flat longitude to convected (-diffused) longitude.
Function of physical location. -/
def δ : ℝ → R3 → ℝ :=
  passive r.s.L (r.ν f) (r.vel f) (r.lonSrc f) (r.p.start f) 0

/-- Return displacement to flat longitude. Function of graph coordinates. -/
def θ (t : ℝ) : R3 → ℝ := invShift (fun x => r.δ f t (r.s.c.F t x))

def flat (t : ℝ) (x : R3) : R3 := x + r.θ f t x • ez

/-- Transport equation and validity of inverse graph. -/
structure Graphed (h : ℕ) : Prop where
  δ_reg : CxPer (h+4 : ℕ) r.s.L (r.δ f) (r.p.I f)
  δ_initial : r.δ f (r.p.start f) = 0
  passive : Passive (r.ν f) (r.vel f) (r.lonSrc f) (r.δ f) (r.p.I f)
  source : ∀ t ∈ r.p.I f, ∀ x ∈ r.p.strip 10,
    r.lonSrc f t (r.s.c.F t x) = r.s.c.lonSrc t (r.p.nu f) (r.b f t) x
  graphing : ∀ t ∈ r.p.I f, Graphing (r.s.c.F t) (r.p.strip 10) (r.δ f t) (r.θ f t)

end Run

/-- The special choice used in the proof for right-continuous time dependence. -/
def Dr : Dynamics := ⟨Run.ω, Run.m, Run.δ, Run.θ⟩

def Fluid.vis : Fluid → Bool
  | .euler => false
  | .visc => true

/-- Graph estimation frame. We can use either frame for the basic variables;
only a few quantities (e.g. the vertical derivative scale) depend on the choice. -/
def Param.frame (p : Param) (s : Schedule) (f : Fluid) : Frame where
  toChart := s.c
  V := if f.vis then p.V else p.V ^ (0.5 : ℝ)
  fast := false
  q0 := 1
  m0 := 1
  γ := fun _ => p.gamma

abbrev Run.frame (r : Run) := r.p.frame r.s

namespace Run
variable (r : Run) (f : Fluid)

/-- Graph state at the point given by its flat coordinates. -/
def flatState (t : ℝ) (y : R3) : GS :=
  (r.frame .visc).readState t (r.m f t) (r.ω f t) (r.δ f t) y

/-- Graph state. -/
def g (t : ℝ) (x : R3) : GS := r.flatState f t (r.flat f t x)

end Run
end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
