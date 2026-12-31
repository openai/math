module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Basic

/-!
# Interface: ingredients for exterior Kerr controller

Here only data; see downstream
contracts for estimates.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false

noncomputable section
open SmoothBranching
open SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Spatial connection perturbation at a sample time. -/
abbrev Snapshot := V 3 → Fin 3 → TAlg

class Ctrl where
  /-- Measure the four parameters: mass deviation and spin. -/
  measure : Snapshot →ₗ[ℝ] V 4
  /-- Recover infinitesimal gauge, in the measurement annulus. -/
  prim : Snapshot →ₗ[ℝ] (V 3 → TAlg)
  /-- Transport an infinitesimal gauge for duration `s` along a thread;
  `y` is the *final* position. -/
  carry (s : ℝ) (y : V 3) : TAlg →L[ℝ] TAlg

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
