module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Arrow
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TraceDefinition
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Execution
import OAI.Analysis.AsymptoticField.Growth
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.StationProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.HarmonicSynthesis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Rescaling

/-!
# Paper I, arithmetic and stable storage: concluding the proof

Theorem `result` below.

* Choose exponents, then fit a bank layout into our internal cell
  conventions by changing units (`Window.q`).
* For each such bank, verify numerical criteria (including for
  allowing the cost of motion synthesis).
* To conclude for sufficiently large `n`, use the scale theorems:
  on a counterexample sequence, synthesis gives a device for
  the needed commands; with it, have a full rig, so get the
  arrow library, hence public execution.

## Choice of scales

Geometric, optical, pulse exponents `g ≪ s ≪ b`, fixed before V is made
large. Public budgets and array dimensions under exponent `A ≪ g`.
We allow considerable freedom, e.g. extra cell size factors. Either buffer
or pitch (or both) might grow at a very small power `d`; neither d nor
the memory power K is needed when choosing the pulse cost exponent.

`Window`: numerical setup, in the public length base n. We will also
use the rounded-up base m to invoke the gate and motion theorems.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter

namespace VorticityPreparation.LocalizedVorticity.Arithmetic

open PotentialSynthesis

structure Exponents where
  D : ℕ -- from uncut theorem
  A : ℝ
  g : ℝ
  s : ℝ
  b : ℝ
  η : ℝ
  K : ℝ
  d : ℝ
  base : 2 ≤ A
  geo : 1000 * A ≤ g
  optics : (synthExp + 1 : ℝ) * (10 ^ 16 * g) ≤ s
  pulse : 10 ^ 20 * s ≤ b
  small : η ∈ Ioc 0 0.00001
  rich : 10 ^ 50 * b ≤ K * η
  thin : d ∈ Ioc 0 1

namespace Exponents
variable (e : Exponents)

def buffer := e.d / 160

theorem buffer_pos : 0 < e.buffer := div_pos e.thin.1 (by norm_num)
theorem base_pos : 0 < e.A := by linarith [e.base]
theorem geo_pos : 0 < e.g := by linarith [e.base, e.geo]

theorem optics_min : 10 ^ 12 * e.g ≤ e.s := by
  pay [e.optics, e.geo_pos, Nat.cast_nonneg (α := ℝ) synthExp]
theorem optics_pos : 0 < e.s := by pay [e.geo_pos, e.optics_min]
theorem pulse_min : 10 ^ 18 * e.s ≤ e.b := by pay [e.optics_pos, e.pulse]
theorem pulse_pos : 0 < e.b := by pay [e.optics_pos, e.pulse_min]
theorem K_pos : 0 < e.K :=
  pos_of_mul_pos_left ((mul_pos (by positivity) e.pulse_pos).trans_le e.rich) e.small.1.le

/-- Purely numerical lower bounds imposed on the rounded-up base. -/
structure Large (m : ℝ) : Prop where
  huge : 10 ^ 6 ≤ (m ^ e.buffer) ^ (1e-6 : ℝ)
  read : splitCost ≤ m ^ e.buffer
  dur : e.D ≤ (m ^ e.buffer) ^ (1e-6 : ℝ)
  log : Real.log (m ^ (e.K * e.A)) ≤ (m ^ e.buffer) ^ (1e-6 : ℝ)
  level : Real.exp (2 * e.A) ≤ m ^ e.buffer

end Exponents

structure Window (e : Exponents) where
  n : ℝ
  N : ℕ
  γ : ℝ
  R : ℝ
  W : ℝ
  L : ℝ
  two : 2 ≤ n
  pitch : (N : ℝ) ∈ Icc (n ^ e.d) (n ^ e.A)
  vary : γ ∈ Icc (-e.A) e.A
  radius : R ∈ Icc (n ^ (-e.A)) (n ^ e.A)
  width : W ∈ Icc (n ^ e.d * R) (n ^ (2 * e.A))
  period : L ∈ Icc (1000 * W) (n ^ (3 * e.A))
  large : e.Large ⌈n⌉₊

namespace Window
open Analysis.AsymptoticField
variable {e : Exponents} (x : Window e)

def m : ℝ := ⌈x.n⌉₊

-- Scale hierarchy:
-- * T: small growing power for pitch/workspace margins.
-- * B/Bmax: public budget, and rounded-base version.
-- * G: large geometric budget; H, apparatus size parameter.
-- * J/P: internal/external pulse cost.
-- * U: even covers the reciprocal minimum level (power can depend on K).
def T := x.m ^ e.buffer
def B := x.n ^ e.A
def Bmax := x.m ^ e.A
def G := x.m ^ e.g
def H := x.m ^ (100 * e.g)
def J := x.m ^ e.b
def P := x.n ^ (6 * e.b)
def U := x.m ^ (e.K * e.A)

def p := bank e.η e.K x.n x.γ x.N x.L
def floor := x.p.V ^ (-e.A)

-- Length rescaling to put public site array in unit ball.
-- Also reduce the nominal pitch parameter for use with internal
-- gated layout. Vorticity unit preserved.
def zoom := x.R⁻¹
def q : Cell where
  N := x.p.N / 128
  V := x.p.V / x.zoom
  E := x.p.E * x.zoom ^ ((1 : ℝ) / 3.05)
  h := x.zoom * x.p.h
  L := x.zoom * x.p.L

/-! ## Basic inequalities

We provide comparisons between the scales for use in price
tactics (`pay`). For example `geometry` permits paying even
the 1000th power of public budget within the geometric budget.
-/

theorem one_n : 1 ≤ x.n := one_le_two.trans x.two
theorem n0 : 0 < x.n := zero_lt_one.trans_le x.one_n
theorem ceil : x.n ≤ x.m := Nat.le_ceil _
theorem one_m : 1 ≤ x.m := x.one_n.trans x.ceil
theorem m0 : 0 < x.m := x.n0.trans_le x.ceil
theorem square : x.m ≤ x.n ^ (2 : ℝ) := by unfold m; pay [x.two, Nat.ceil_lt_add_one x.n0.le]

theorem round_le {a b c : ℝ} (h : 0 ≤ a * b) (h' : 2 * (a * b) ≤ c) :
    (x.m ^ a) ^ b ≤ x.n ^ c := by
  rw [← Real.rpow_mul x.m0.le]
  refine (Real.rpow_le_rpow x.m0.le x.square h).trans ?_
  rw [← Real.rpow_mul x.n0.le]
  exact Real.rpow_le_rpow_of_exponent_le x.one_n h'

theorem cash_le {a b c : ℝ} (h : a * b ≤ c) :
    (x.m ^ a) ^ b ≤ x.m ^ c := by
  rw [← Real.rpow_mul x.m0.le]
  exact Real.rpow_le_rpow_of_exponent_le x.one_m h

theorem thin : x.T ^ (80 : ℝ) ≤ x.n ^ e.d :=
  x.round_le (mul_nonneg e.buffer_pos.le (by norm_num)) (by unfold Exponents.buffer; linarith)

@[local trop_rule] theorem token :
    Trop.Trigger x.T (0 < x.T ∧ 10 ^ 6 ≤ x.T ^ (1e-6 : ℝ)) :=
  ⟨Real.rpow_pos_of_pos x.m0 _, x.large.huge⟩

@[local trop_rule] theorem public_budget :
    Trop.Trigger x.B (x.T ^ (80 : ℝ) ≤ x.B) :=
  x.thin.trans (Real.rpow_le_rpow_of_exponent_le x.one_n (e.thin.2.trans (one_le_two.trans e.base)))

@[local trop_rule] theorem width_budget :
    Trop.Trigger x.Bmax (x.B ≤ x.Bmax) :=
  Real.rpow_le_rpow x.n0.le x.ceil e.base_pos.le

@[local trop_rule] theorem geometry :
    Trop.Trigger x.G (x.Bmax ^ (1000 : ℝ) ≤ x.G) :=
  x.cash_le ((mul_comm ..).trans_le e.geo)

@[local trop_rule] theorem synthesis_cap :
    x.H = x.G ^ (100 : ℝ) :=
  (congrArg (fun b => x.m ^ b) (mul_comm ..)).trans (Real.rpow_mul x.m0.le ..)

@[local trop_rule] theorem pulse :
    Trop.Trigger x.J (x.G ^ (1e20 : ℝ) ≤ x.J) :=
  x.cash_le (by linarith [e.geo_pos, e.optics_min, e.pulse])

@[local trop_rule] theorem public_pulse :
    Trop.Trigger x.P (x.J ^ (3 : ℝ) ≤ x.P) :=
  x.round_le (mul_nonneg e.pulse_pos.le (by norm_num)) (by linarith)

@[local trop_rule] theorem pitch_range :
    Trop.Trigger x.p.N (x.T ^ (80 : ℝ) ≤ x.p.N ∧ x.p.N ≤ x.B) :=
  ⟨x.thin.trans x.pitch.1, x.pitch.2⟩

@[local trop_rule] theorem radius_range :
    Trop.Trigger x.R (x.B⁻¹ ≤ x.R ∧ x.R ≤ x.B) :=
  ⟨(Real.rpow_neg x.n0.le _).symm.trans_le x.radius.1, x.radius.2⟩

theorem public_pow (a : ℝ) : x.n ^ (a * e.A) = x.B ^ a :=
  (congrArg (fun b => x.n ^ b) (mul_comm ..)).trans (Real.rpow_mul x.n0.le ..)

@[local trop_rule] theorem width_range :
    Trop.Trigger x.W (x.T ^ (80 : ℝ) * x.R ≤ x.W ∧ x.W ≤ x.B ^ (2 : ℝ)) :=
  ⟨(mul_le_mul_of_nonneg_right x.thin (by pay [])).trans x.width.1,
    x.width.2.trans_eq (x.public_pow _)⟩

@[local trop_rule] theorem period_range :
    Trop.Trigger x.p.L (1000 * x.W ≤ x.p.L ∧ x.p.L ≤ x.B ^ (3 : ℝ)) :=
  ⟨x.period.1, x.period.2.trans_eq (x.public_pow _)⟩

@[local trop_rule] theorem memory :
    Trop.Trigger x.p.E (x.J ^ (1e45 : ℝ) ≤ x.p.E) := by
  change (x.m ^ e.b) ^ _ ≤ (x.n ^ e.K) ^ e.η
  rw [← Real.rpow_mul x.n0.le]
  exact x.round_le (mul_nonneg e.pulse_pos.le (by norm_num)) (by linarith [e.rich, e.pulse_pos])

@[local trop_rule] theorem viscosity :
    Trop.Trigger x.p.V (x.p.E ^ (100000 : ℝ) ≤ x.p.V) := by
  change (x.p.V ^ e.η) ^ _ ≤ x.p.V
  have hv : 1 ≤ x.p.V := Real.one_le_rpow x.one_n e.K_pos.le
  rw [← Real.rpow_mul (zero_le_one.trans hv)]
  exact (Real.rpow_le_rpow_of_exponent_le hv (by linarith [e.small.2])).trans_eq (Real.rpow_one _)

@[local trop_rule] theorem cell :
    Trop.Trigger x.p.h
      (x.B⁻¹ * x.p.V ^ (-2 / 3 : ℝ) * x.p.E ≤ x.p.h ∧
        x.p.h ≤ x.B * x.p.V ^ (-2 / 3 : ℝ) * x.p.E) := by
  have bot : x.B⁻¹ ≤ x.n ^ x.γ :=
    (Real.rpow_neg x.n0.le _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le x.one_n x.vary.1)
  have top : x.n ^ x.γ ≤ x.B := Real.rpow_le_rpow_of_exponent_le x.one_n x.vary.2
  have he : x.p.h = x.n ^ x.γ * x.p.V ^ (-2 / 3 : ℝ) * x.p.E := rfl
  exact ⟨by pay [bot, he], by pay [bot, top, he]⟩

theorem public_viscosity : x.p.V ^ e.A ≤ x.U :=
  (Real.rpow_mul x.n0.le _ _).symm.trans_le
    (Real.rpow_le_rpow x.n0.le x.ceil (mul_nonneg e.K_pos.le e.base_pos.le))

@[local trop_rule] theorem ultimate :
    Trop.Trigger x.U (x.p.V ^ (2 : ℝ) ≤ x.U) :=
  (Real.rpow_le_rpow_of_exponent_le (by pay []) e.base).trans x.public_viscosity

@[local trop_rule] theorem low_level :
    Trop.Trigger x.floor (x.U⁻¹ ≤ x.floor ∧ x.floor ≤ 1) := by
  have h : 1 ≤ x.p.V := by pay []
  change x.U⁻¹ ≤ x.floor ∧ _
  constructor
  · rw [floor, Real.rpow_neg (zero_le_one.trans h)]
    exact inv_anti₀ (by positivity) x.public_viscosity
  · exact Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr e.base_pos.le)

@[local trop_rule] theorem rescale : x.zoom = x.R⁻¹ := rfl
@[local trop_rule] theorem qN : x.q.N = x.p.N / 128 := rfl
@[local trop_rule] theorem qV : x.q.V = x.p.V / x.zoom := rfl
@[local trop_rule] theorem qE : x.q.E = x.p.E * x.zoom ^ ((1 : ℝ) / 3.05) := rfl
@[local trop_rule] theorem qL : x.q.L = x.zoom * x.p.L := rfl
@[local trop_rule] theorem qh : x.q.h = x.zoom * x.p.h := rfl

theorem pitch_eq : x.q.P = x.p.N := by unfold Cell.P; pay []

/-! ## Exponential margins

Q is an internal uncut-equation cutoff. Its inverse dominates
a fixed-root power of the gate tail budget; the public
discard bound is looser still. All polynomial prices fit.
-/

def Q := Real.exp (x.q.N ^ (0.0084 : ℝ))

@[local trop_rule] theorem reserve :
    Trop.Trigger x.Q (x.U ^ (1e20 : ℝ) ≤ x.Q) := by
  have h : Real.log x.U ≤ x.T ^ (1e-6 : ℝ) := x.large.log
  change x.U ^ _ ≤ _
  rw [Q, Real.rpow_def_of_pos (by pay [])]
  exact Real.exp_le_exp.mpr (by pay [h, Real.log_nonneg (by pay [] : 1 ≤ x.U)])

theorem tail :
    x.Q⁻¹ ≤ x.p.expTail 0.008 := by
  rw [Q, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg (by pay []))

@[local trop_rule] theorem gain :
    Trop.Trigger x.q.gateBudget.gain
      (0 < x.q.gateBudget.gain ∧ x.q.gateBudget.gain ≤ x.Q) :=
  ⟨Real.exp_pos _, Real.exp_le_exp.mpr
    (show x.q.N ^ (0.001 : ℝ) ≤ x.q.N ^ (0.0084 : ℝ) from by pay [])⟩

theorem err_le (D : ℕ) (h : D ≤ x.T ^ (1e-6 : ℝ)) :
    x.q.gateBudget.err ≤ (x.Q ^ D)⁻¹ := by
  rw [Q, ← Real.exp_nat_mul, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg
    (show D * x.q.N ^ (0.0084 : ℝ) ≤ x.q.N ^ (0.0088 : ℝ) from by pay [h]))

@[local trop_rule] theorem err :
    Trop.Trigger x.q.gateBudget.err
      (0 < x.q.gateBudget.err ∧ x.q.gateBudget.err ≤ (x.Q ^ 5)⁻¹) :=
  ⟨Real.exp_pos _, x.err_le 5 (by norm_num; pay [])⟩

@[local trop_rule] theorem δ_eq (p : Cell) : p.δ = p.E ^ (-3.99 : ℝ) := rfl
@[local trop_rule] theorem unit_eq (p : Cell) : p.unit = p.E ^ (-3.05 : ℝ) * p.h := rfl
@[local trop_rule] theorem radius_eq (p : Cell) : p.regRad = p.N ^ (0.1 : ℝ) := rfl

@[local trop_rule] theorem noise :
    Trop.Trigger (haze x.q x.Q x.floor)
      (0 ≤ haze x.q x.Q x.floor ∧ haze x.q x.Q x.floor ≤ (x.Q ^ 2)⁻¹) := by
  unfold Trop.Trigger haze Tunnel.loss strength Arrow.cap
  constructor <;> pay []

theorem budget : x.q.gateBudget ≤ (⟨x.Q, x.Q, x.Q, (x.Q ^ e.D)⁻¹⟩ : Budget) := by
  have h : x.q.V ^ (200000 : ℝ) ≤ x.Q := by pay []
  exact ⟨h, h, x.gain.2, x.err_le _ x.large.dur⟩

theorem uncut : UncutBudget x.q e.D x.Q (x.q.δ / 2) x.J where
  large := x.large.dur.trans (show x.T ^ (1e-6 : ℝ) ≤ x.Q from by pay [])
  L := ⟨by pay [], by pay []⟩
  V := ⟨by pay [], by pay []⟩
  pay := by pay []
  budget := x.budget
  visc := by pay []
  speed := by pay []
  widen := by pay []
  offset := by pay []
  grad := by pay []

theorem split_bounds : 1 ≤ splitCost ∧ splitCost ≤ x.T :=
  ⟨one_le_splitCost, x.large.read⟩

def tol := x.p.E ^ (-0.013 : ℝ)
@[local trop_rule] theorem tol_eq : x.tol = x.p.E ^ (-0.013 : ℝ) := rfl
@[local trop_rule] theorem calm_eq (p : Cell) (B : ℝ) :
    calm p B = B * p.E ^ (-4 : ℤ) := rfl
@[local trop_rule] theorem accuracy_eq (p : Cell) :
    accuracy p = p.E ^ (-0.01 : ℝ) := rfl

/-- Public budgets have the slack needed in the reduction to
smooth execution. -/
theorem outer :
    Headroom x.p x.W x.B splitCost x.tol where
  period := by pay []
  space := by pay []
  radius := by pay []
  v := by pay []
  ample := by pay []
  price := zero_le_one.trans one_le_splitCost
  sky := by pay []
  small := ⟨by pay [], by pay []⟩
  slack := by pay []
  error := by pay [x.split_bounds]

theorem charge : Charge x.p x.q x.floor where
  pos := by pay []
  floor_ok := ⟨by pay [], x.low_level.2⟩
  cap := by unfold Arrow.cap; pay []
  radius := by pay []

/-! ## Installing the pulse device

The motion synthesis theorem supplies a single device covering
all the motion commands, on this aperture. We fix its station here.
-/

open Lens PotentialSynthesis
section
variable (dev : Device)

abbrev seat := x.T ^ 20
abbrev aperture := x.zoom * x.W
def optical := x.m ^ (e.s / 10 ^ 6)

/-- Device funded by geometry (`x.G`), with rapid error
(we request a specific power involving `K`). -/
structure Installed : Prop where
  good : dev.Good synthExp (2 * x.seat) x.aperture x.H x.H
  cost : dev.L ≤ x.G
  err : dev.ε ≤ x.U ^ (-100 : ℝ)

theorem limits : 1 ≤ 2 * x.seat ∧ 2 * x.seat ≤ x.aperture ∧ x.aperture ≤ x.H :=
  ⟨by pay [], by pay [], by pay []⟩

/-- Station for all motion commands. In particular `optical`
also covers the synthesis cost raised using the synthesis degree:
that's why we required the optical exponent to be large enough
in terms of both geometry exponent and synthesis degree. -/
def station : Station where
  device := dev
  L := x.q.L
  P := x.J
  spatial := x.optical
  r := 2 * x.seat
  W := x.aperture
  N := x.H
  H := x.H
  cost := x.optical

def rig := (x.station dev).rig 0 x.seat (x.seat + 1) (x.T ^ 2) x.T x.B

namespace Installed
variable {x dev} (h : x.Installed dev)

theorem optical_min :
    (x.H ^ synthExp) ^ 10 ≤ x.optical := by
  rw [← pow_mul, ← Real.rpow_natCast]
  refine x.cash_le ?_
  push_cast
  linarith [e.optics, e.geo_pos, e.optics_pos]

include h

theorem motion_cost : 8 * (dev.L * x.H ^ synthExp) ^ 3 ≤ x.optical := by
  have hc : x.G ≤ x.H ^ synthExp :=
    (show x.G ≤ x.H from by pay []).trans (le_self_pow₀ (by pay []) synthExp_pos.ne')
  pay [h.cost, h.good.one_le, hc, optical_min (x := x)]

theorem station : (x.station dev).Good := by
  refine ⟨synthExp, h.good, ?_, synthExp_pos.ne', h.motion_cost, ?_, ?_, ?_⟩
  · exact ⟨x.limits.1, x.limits.2.1, by change 1 ≤ x.H; pay [],
      max_le le_rfl x.limits.2.2⟩
  · change 2 * (dev.L * max x.H x.aperture ^ synthExp) ^ 3 ≤ x.optical
    rw [max_eq_left x.limits.2.2]
    have hL := h.good.one_le
    have hH : 0 < x.H := by pay []
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8)
      (by positivity)).trans h.motion_cost
  · change 1 ≤ x.J
    pay []
  · change 100 * (10 * x.aperture) ≤ x.q.L
    unfold aperture
    rw [mul_left_comm (10 : ℝ) x.zoom, mul_left_comm (100 : ℝ) x.zoom, ← mul_assoc (100 : ℝ) 10]
    norm_num
    pay []

theorem valid :
    (x.rig dev).Good x.q ∧ (x.rig dev).Does x.H x.optical := by
  have one : 1 ≤ x.seat := by pay []
  have seat : x.seat + ‖(0 : R3)‖ < (x.station dev).r := by
    change _ < 2 * x.seat
    rw [norm_zero, add_zero]
    pay []
  have room : Station.room 0 x.seat ≤ x.seat + 1 := by simp [Station.room]
  have work : x.seat + 1 ≤ 10 * (x.station dev).W := by
    change _ ≤ 10 * x.aperture
    pay []
  exact ⟨h.station.valid rfl one seat room work (fun _ hx => hx.elim),
    h.station.does le_rfl le_rfl seat⟩

omit h in
theorem zoom_ok : Zoom x.p x.q x.zoom :=
  ⟨by pay [], rfl, rfl, rfl, by pay []⟩

theorem signal :
    SignalBox x.p x.q x.zoom x.W x.P (calm x.p x.B) (x.q.δ / 2) (x.rig dev).pay where
  toZoom := zoom_ok
  L := x.outer.period
  V := x.outer.v
  half := x.outer.sky
  widen := by pay []
  space := x.outer.space
  period_ok := rfl
  aperture := fun y hy => by
    change ‖y + 0‖ ≤ _ at hy
    rw [add_zero] at hy
    exact hy
  size := by change 1 ≤ x.J; pay []
  time := by change x.J ≤ _; pay []
  rate := by change _ ≤ x.J⁻¹; pay []
  cost := by
    change x.zoom⁻¹ * (x.J + x.J * dev.ε) ≤ _
    pay [h.err, h.good.nonneg]
  weather := by
    rw [show (x.rig dev).pay.P = x.J from rfl,
      show (x.rig dev).pay.ε = x.J * dev.ε from rfl]
    pay [h.err, h.good.nonneg]

/-- Numerical hypotheses for the whole execution. -/
theorem mounted :
    Mounted x.p x.q x.zoom (x.rig dev)
      x.R x.W x.P x.B x.floor splitCost x.tol e.D x.Q (x.q.δ / 2) (2 * e.A) where
  outer := x.outer
  signal := h.signal
  uncut := x.uncut
  charge := x.charge
  weights := by pay []
  data := by pay [x.split_bounds]
  slack := by pay [extractCost_le]
  noise := x.noise.1
  cut := by pay [extractCost_le, x.tail]
  tail := by pay [x.tail]
  wide := by change x.seat + 1 < _; pay []
  cores := by pay []
  pitch := x.pitch_eq
  grid := ⟨x.N, x.pitch_eq⟩
  regular := rfl
  radius := by pay []
  gap := by pay []
  length := by pay []
  space := by pay []
  separate := by pay []
  duration := by rw [show (x.rig dev).speed = x.B from rfl]; pay []
  degree := ⟨by linarith [e.base], (Real.le_log_iff_exp_le (by pay [])).mpr
    (x.large.level.trans (show x.T ≤ x.q.V from by pay []))⟩
  floor_le := by
    rw [← mul_neg, Real.rpow_mul (by pay [])]
    exact Real.rpow_le_rpow_of_nonpos (by pay []) (by pay []) (neg_nonpos.mpr e.base_pos.le)

end Installed
end

/-! ## Building the bank at nonstandard scales

Use motion synthesis at the specified aperture. Obtain a rig
there, with scale hypotheses for using the arrow library.
-/

theorem stroke : StrokeSize x.q where
  h_pos := by pay []
  L_pos := by pay []
  E_one := by pay []
  V_one := by pay []
  V_min := by pay []
  L_max := by pay []
  L_min := by pay []
  h_max := by pay []
  h_min := by pay []

theorem regularity :
    (x.q.V ^ ((2 : ℝ) / 3) * x.q.h / x.q.E) ∈ Icc x.G⁻¹ x.G :=
  ⟨by pay [], by pay []⟩

theorem seat_range :
    1 ≤ x.T ^ 2 ∧ x.T ^ 2 ≤ x.G ∧
    1 ≤ x.T ∧ x.T ≤ x.T ^ 2 ∧ x.T ^ 2 * x.T ^ 9 ≤ x.seat :=
  ⟨by pay [], by pay [], by pay [], by pay [], by pay []⟩

theorem gap :
    x.m ^ (10 ^ 12 * e.b) ≤ x.q.E := by
  rw [mul_comm, Real.rpow_mul x.m0.le]
  change x.J ^ _ ≤ _
  pay []

section
variable {X : RepresentativeSequence (Window e)} (large : ∀ i : ℕ, (i : ℝ) ≤ (X i).n)
include large

@[implicit_reducible]
def scale : Scale :=
  Scale.ofNat (fun i => ⌈(X i).n⌉₊)
    (fun i => by exact_mod_cast (X i).two.trans (Nat.le_ceil _))
    (fun m => Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun i hi =>
      hi.trans (Nat.cast_le.mp ((large i).trans (X i).ceil))))

theorem install :
    ∃ dev : RepresentativeSequence Device, Ev i, (X i).Installed (dev i) := by
  let := scale large
  have poly : PolyGrowth (fun i => (X i).H) := by
    refine polyGrowth_iff_le_scalePower.mpr ⟨100 * e.g, Eventually.of_forall fun i => ?_⟩
    change ‖(X i).H‖ ≤ (X i).H
    exact le_of_eq (Real.norm_of_nonneg (by pay []))
  obtain ⟨dev, cost, err, spec⟩ := synthesis
    (fun i => 2 * (X i).seat) (fun i => (X i).aperture) (fun i => (X i).H) _
    (Eventually.of_forall fun i =>
      let ⟨a, b, c⟩ := (X i).limits
      ⟨a, b, b.trans c, c, le_rfl⟩) poly
  refine ⟨dev, ?_⟩
  filter_upwards [cost e.g e.geo_pos, rapid_iff_le_scalePower.mp err ((e.K * e.A) * (-100)), spec]
    with i hc he hs
  rw [Pi.one_apply, abs_one, mul_one] at hc
  refine ⟨hs, (le_abs_self _).trans hc, ?_⟩
  unfold U
  rw [← Real.rpow_mul (X i).m0.le]
  exact (le_abs_self _).trans he

theorem grows (f : RepresentativeSequence ℝ) (h : ∀ i, (X i).T ≤ f i) :
    letI := scale large; Grows f :=
  ⟨e.buffer, e.buffer_pos, Eventually.of_forall h⟩

theorem strokeScale :
    letI := scale large; StrokeScale (fun i => (X i).q) := by
  let := scale large
  refine ⟨Eventually.of_forall fun i => (X i).stroke, grows large _ ?_, ?_⟩
  · intro i; pay []
  · refine polyGrowth_iff_le_scalePower.mpr ⟨e.K * e.A, Eventually.of_forall fun i => ?_⟩
    change ‖(X i).q.V‖ ≤ (X i).U
    rw [Real.norm_of_nonneg (by pay [])]
    pay []

variable {dev : RepresentativeSequence Device} (hd : Ev i, (X i).Installed (dev i))
include hd

theorem rigScale :
    letI := scale large; RigScale (fun i => (X i).q) (fun i => (X i).rig (dev i)) e.g e.s e.b := by
  let := scale large
  exact {
    toStrokeScale := strokeScale large
    pos := e.geo_pos
    opt := e.optics_min
    final := e.pulse_min
    gap := Eventually.of_forall fun i => (X i).gap
    main := Eventually.of_forall fun i =>
      show 1 ≤ (X i).q.N ∧ (X i).q.N ≤ (X i).G from ⟨by pay [], by pay []⟩
    cell := Eventually.of_forall fun i => by rw [scalePower_neg]; exact (X i).regularity
    good := hd.mono fun _ hi => hi.valid.1
    seat := Eventually.of_forall fun i => (X i).seat_range
    margin := grows large _ fun _ => le_rfl
    pay := Eventually.of_forall fun _ => rfl
    does := hd.mono fun _ hi => hi.valid.2
  }

theorem pocket :
    letI := scale large
    PocketScale (fun i => (X i).q) (fun i => (X i).rig (dev i)) (fun _ => 2) e.A e.g e.s e.b := by
  let := scale large
  exact {
    toRigScale := rigScale large hd
    width := e.base_pos
    base := Eventually.of_forall fun i => show (X i).q.N ≤ (X i).Bmax from by pay []
    power_le_N := grows large _ (fun i => by pay [])
    radius := Eventually.of_forall fun i => show 2 ∈ Icc 1 (X i).Bmax from ⟨one_le_two, by pay []⟩
    within := Eventually.of_forall fun i => show (X i).T * 2 ≤ (X i).T ^ 2 from by pay []
    speed := Eventually.of_forall fun i =>
      show (X i).B ∈ Icc 1 (X i).Bmax from ⟨by pay [], by pay []⟩
  }

end

/-! ## Conclusion: arithmetic and stable storage -/

private theorem eventually_large (e : Exponents) :
    ∀ᶠ m in atTop, e.Large m := by
  have tb := tendsto_rpow_atTop e.buffer_pos
  have tb' := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1e-6)).comp tb
  have ho := (isLittleO_log_rpow_atTop
    (mul_pos e.buffer_pos (by norm_num : (0 : ℝ) < 1e-6))).const_mul_left (e.K * e.A)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tb'.eventually (eventually_ge_atTop (10 ^ 6)),
    tb.eventually (eventually_ge_atTop splitCost),
    tb'.eventually (eventually_ge_atTop (e.D : ℝ)), ho.bound zero_lt_one,
    tb.eventually (eventually_ge_atTop (Real.exp (2 * e.A)))]
    with m hm h r d l v
  refine ⟨h, r, d, ?_, v⟩
  rw [Real.log_rpow hm, ← Real.rpow_mul hm.le]
  exact (le_abs_self _).trans (l.trans_eq
    ((one_mul _).trans (Real.norm_of_nonneg (Real.rpow_nonneg hm.le _))))

private def HasGates (e : Exponents) (reg : ℝ → Register) : Prop :=
  ∀ [Scale] ⦃p r⦄, PocketScale p r (fun _ => 2) e.A e.g e.s e.b →
    Ev i, Arrow.Library (p i) (r i) 2 (reg (p i).N)

private def Success {e : Exponents} (reg : ℝ → Register) (x : Window e) : Prop :=
  Calibrated x.p (reg x.q.N) splitCost ∧
    Capabilities x.p envelope (reg x.q.N) x.R x.W x.P x.B x.floor

private theorem eventually_success
    [KernelTheory] [Chamber.ViscousTheory]
    (e : Exponents) (reg : ℝ → Register)
    (law : Track.UncutLaw e.D) (gates : HasGates e reg) :
    ∃ n₀ : ℝ, ∀ x : Window e, n₀ ≤ x.n → Success reg x := by
  -- Counterexample sequence.
  by_contra! bad
  choose X hx fail using (fun i : ℕ => bad i)
  let := Window.scale hx
  obtain ⟨dev, hd⟩ := Window.install hx
  obtain ⟨i, h, lib⟩ := (hd.and (gates (Window.pocket hx hd))).exists
  have cal := calibrated (p := (X i).p) lib.good (by pay [])
  have move : MapsTo (shrink (X i).zoom) ((X i).rig (dev i)).pay.A
      (PotentialSynthesis.BasicOn (Metric.ball 0 (X i).W)) :=
    fun _ hu => PotentialSynthesis.mapsTo_BasicOn_rescale h.signal.pos le_rfl
      (Station.allowed_eq_BasicOn.le hu)
  refine fail i ⟨cal, ?_⟩
  apply SmoothBank.capabilities _ (X i).outer cal (by pay [])
  exact SmoothBankFor.mono (h.mounted.bank move law lib) Train.of_scoreOn

end Window

open Window Analysis.AsymptoticField Lens PotentialSynthesis

public theorem result [Wash.API] [SlotMove.API] [Quad.API]
    [Track.UncutAPI]
    [KernelTheory] [Chamber.ViscousTheory] :
    ArithmeticAndStableStorage := by
  obtain ⟨reg, C, _, lib⟩ := Arrow.eventual
  obtain ⟨D, law⟩ := Track.uncut
  refine ⟨envelope, profile_envelope, splitCost, fun N => reg (N / 128), ?_⟩
  intro A base η small
  let g := max (1000 * A) (C * A)
  let s := (synthExp + 1 : ℝ) * (10 ^ 16 * g)
  let b := 10 ^ 20 * s
  refine ⟨6 * b, ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 50 * b / η)] with K rich
  intro d thin
  let e : Exponents :=
    ⟨D, A, g, s, b, η, K, d, base, le_max_left ..,
      le_rfl, le_rfl, small, (div_le_iff₀ small.1).mp rich, thin⟩
  obtain ⟨n₀, win⟩ := eventually_success e reg law
    (fun pocket => lib pocket (le_max_right ..))
  obtain ⟨m₀, large⟩ := eventually_atTop.mp (eventually_large e)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop n₀, eventually_ge_atTop m₀]
    with n two hn hm
  intro N pitch γ vary R radius W width L period
  exact win ⟨n, N, γ, R, W, L, two, pitch, vary, radius, width, period,
    large _ (hm.trans (Nat.le_ceil _))⟩ hn

end VorticityPreparation.LocalizedVorticity.Arithmetic

end

end OAI.MathematicalPhysics.NavierStokes
