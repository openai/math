module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric

/-!
# Preparation data for the outward route

This sits between the raw route (increasing-regularity legs `n : ℕ`)
and the laser calibration. Compare good settings in PRS II.C.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

open Cyl

structure Manifest where
  /-- Damping setting along the raw path, Cartesian radius-normalized. -/
  d : ℕ → unitInterval → V 4 → V 4
  /-- Sensor-free tube radius (in chamber coordinates) for locating the implants. -/
  δ : ℕ → ℝ
  /-- Rate floor, per unit outward time. -/
  toll : ℕ → ℝ
  /-- Smooth approximation to the raw geometry; used at frequency scale K.
  Not itself required to solve a field equation exactly. -/
  G : ℕ → unitInterval → ℝ → Fabric
  /-- Smooth approximation to `d`. -/
  T : ℕ → unitInterval → ℝ → V 4 → V 4

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
