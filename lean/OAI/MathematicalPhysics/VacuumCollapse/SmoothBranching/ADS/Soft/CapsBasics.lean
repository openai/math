module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsNeedle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Soft wave conventions

For the soft argument of the long reversal (ADS ysoft). Common notation for

* `puff`, `mist`, loss budgets with respect to the pump scale,
* reality, mirror symmetry, frequency cones and domain conventions
  (`Musical`, `Score`),
* `pulseDay`, where the early-time forcing stops.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Micro Years
open scoped Real

/-- Positive-mirror projection. -/
def wallPart : COp WaveIx WaveIx :=
  (2 : ℂ)⁻¹ • (1 + reflectWave .wall)

/-- Odd projection for spatial inversion. -/
def oddPart : COp WaveIx WaveIx :=
  (2 : ℂ)⁻¹ • (1 - reflectWave .inversion)

structure Musical [Period] (r : ℝ) (x : Wave) : Prop where
  cone : InCone r x
  tt : IsTT x
  mirror : reflectWave .wall x = x
  real : cbar x = x

open Classical in
/-- A choice of a pane close to a given time. -/
def paneAt [Period] (t : ℝ) : Pane :=
  epsilon fun i => arc t (mark i) ≤ 1

def date (j : ℕ) : ℝ := 2 * π * j

variable [Request] [Design]

/-- Final day (exclusive) of the early-time angular forcing. -/
def pulseDay [Moment] [Tempo] : ℕ :=
  ⌈chi * Real.log N / (2 * π * sigma)⌉₊

/-- Weight including the initial-size factor so as to be
approximately unit early on. -/
def wgt [Moment] [Tempo] [Horizon] (i : Pane) : ℝ :=
  m * W (mark i)

variable [Scene]

abbrev puff : Budget := Budget.subpow 0 M⁻¹
abbrev mist : Budget := Budget.poly 0 M⁻¹

/-- Conic fields on the reversal cylinder. We also record here
regularity for justifying manipulations, and a polynomial bound at
a fixed order of regularity. -/
structure Score (r : ℝ) (x : Hy Wave) : Prop where
  musical : Ev (Musical r x)
  full : Full x
  bound : OBall coarse (RM.full 8) x 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
