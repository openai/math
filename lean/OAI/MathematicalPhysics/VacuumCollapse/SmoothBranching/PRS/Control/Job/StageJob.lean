module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.Ribbon

/-!
# WKB linear problems

Two modes for the linear jobs in the radiation construction.
* Unit twists, allowing command response: `pin = false`.
* Pinned spectral tests (possibly bordered), command fixed: `pin = true`.

This file is just low parameters, not their suitability predicate. That predicate
depends e.g. on a clearance test against the macro problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control

set_option autoImplicit false

@[expose] public section

open Cyl Ultra

/-- Linear job parameters. -/
structure Job where
  /-- Which chamber supports the force. -/
  side : Bool
  pin : Bool
  /-- Twist. -/
  z : Hy ℂ
  /-- Source, in two real channels, in the Cartesian WKB normalization. -/
  f : Hy (Bool → Fabric)
  /-- Border, or blank. -/
  band : Hy Replay.Band
  /-- Target for border functional. -/
  goal : Hy ℂ
  /-- Macro border handle readback with pure unit border input. -/
  defect : Hy ℂ

/-- Pure unit border input. Controlled readback here is used for
detecting spectral-rank jumps. -/
def Job.Special (j : Job) : Prop :=
  j.pin ∧ Ev (j.f = 0 ∧ j.goal = 1)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control
