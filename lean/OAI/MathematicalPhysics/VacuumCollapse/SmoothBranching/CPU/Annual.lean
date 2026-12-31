module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock

/-!
# Annual calendar tickets

See Vb and Ve2.2. Our choice of stationary request on each plate
(of each year). There's also an auxiliary (zero-tilts) trial. The tuner
performs the leading-order programming of wires: given the auxiliary
ticket, it chooses tilt settings for each eligible bank.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
noncomputable section

open Stab Ultra Code Param

/-- A trial request with its interpretation as a program of lenses.
No plate index dependency — the same trial can occur on different plates.
Its stationary solution given by `factory`. -/
@[ext] structure Trial where
  /-- Request including common `h`, prescribed detuning and red rate,
  bridge-specific inverse slips, Taylor coefficients for lens settings. -/
  req : Req
  /-- Per-bank scale. -/
  wave : Bool → ℝ
  /-- Per-bank slip in cycles. -/
  N : Bool → ℝ
  /-- Defocus. -/
  Q : Bool → ℝ
  /-- Lens polynomial parameters. -/
  focus : Link → Focus
  /-- Normalized linear and quadratic tilt settings. -/
  tilt : Link → ℝ × ℝ
  deriving Inhabited

/-- Calendar trials, before and after programming tilts. -/
class Annual where
  aux : Hy (Plate → Trial)
  actual : Hy (Plate → Trial)

export Annual (aux actual)

/-- Actual ticket for each plate. -/
def ticket [Bench] [Stock] [Annual] : Hy (Plate → Station) :=
  fun p => factory (actual p).req

/-- Tuner for an eligible bank. From the auxiliary solution and
bank year, gives each of the bank's normalized tilt settings.
Before tapering. -/
class Tuner where
  recipe : Hy (Trial → ℕ → Link → ℝ × ℝ)

export Tuner (recipe)

/-- Wavelength parameter of this gate's bank at this cycle. -/
def gateH [Cal.Device] [Annual] : Hy (Gate → ℤ → ℝ) :=
  fun g i => (actual (cal.label i)).wave g.bank

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
