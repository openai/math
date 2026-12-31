module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TokenMake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.CircuitActive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerComplete
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local calibration prescription for tokens

Internal definitions behind `Token.Linear`. Pull a payload to
leaf labels and offset the reserved gain. At nominal LF and
epoch 0 this gives a positive-component scalar readout map `T`.
Around label center, on slower profiles than the locality scale,
it is an invertible multiplier plus a graded error.

Correct by iteration. For the multiplier choose `m := T(1)`;
choose a slow reciprocal `R`, valid on a subpower ball.
Given payload `F`, solve `Y = R * (F + (m * Y - T(Y)))`.
On the ball this ensures `T(Y) = F`, modulo negligible.

An internal pointwise power limit (modulus after normalizing
by payload size), then universal smooth reconstruction, gives
a choice of the solution.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token

set_option autoImplicit false

open scoped Price

open Ep (K)

variable [Epoch]

@[price_unfold] def stepSize := Ep.m / 3

def cadence (n : ℕ) : ℝ := -(n * stepSize)

def amplitude (F : Dac.Scalar) : ℝ := 1 + ⨆ x, ‖F x‖

def cutoff : ContDiffBump (0 : X 3) := ⟨1/2, 1, by norm_num, by norm_num⟩

def hood (r : ℝ) (x : X 3) : ℂ := cutoff (r⁻¹ • x)

variable [Cur] (t : Token)

def load (F : Dac.Scalar) : Dac.Scalar :=
  K.val ^ (-reserve) • (fun x => F (t.line.pull.inv.mv x))

/-- DAC token at line entrance (all before Neumann correction). -/
def pre (f : LF) (i : ℤ) (F : Dac.Scalar) : Profile :=
  Dac.token t.dacRegion t.leafId f (i - ticks) (t.load F)

/-- After linear relay. -/
def post (f : LF) (i : ℤ) (F : Dac.Scalar) : Profile :=
  t.line.transfer f (i - ticks) (t.pre f i F)

def T (F : Dac.Scalar) : Dac.Scalar := t.out.pos (t.post 0 0 F)

def m : Dac.Scalar := t.T 1

/-- Distance to the multiplier graph (from origin; scale space
to have room). In particular at labels with `‖x‖ < 8 * t.rad`,
`‖t.m x‖` is at least `t.rad`. -/
def rad : ℝ := ⨅ x, max (‖x‖/8) ‖t.m x‖

def R : Dac.Scalar := hood (4 * t.rad) * t.m⁻¹

def step (F Y : Dac.Scalar) : Dac.Scalar := t.R * (F + (t.m * Y - t.T Y))

def stage (F : Dac.Scalar) : ℕ → Dac.Scalar
  | 0 => 0
  | n+1 => t.step F (stage F n)

def provisional (F : Dac.Scalar) (x : X 3) : ℂ :=
  amplitude F • (K.ball ℂ).iterLimit cadence (fun n => (amplitude F)⁻¹ • t.stage F n x)

/-- Neumann solution. -/
def prepared (F : Dac.Scalar) : Dac.Scalar := K.recon (t.provisional F)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token
