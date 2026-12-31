module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon

/-!
# Shared parameters for the closed-horizon case

This file, split off to minimize imports, declares two classes providing shared
objects, in the Skolem pipeline convened.

* `Helpers`: some geometry from the station in Engine stage B, before solving for
  the horizons. Recall that here `n : ℕ` indexes the late launches; these helpers
  are common to all launches. E spacing conventions are in `World.Coords`.
* `Passage`: our actual horizons and repaired metrics in Stage In (into exterior
  construction). All the guarantees about these objects are eventual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed

set_option autoImplicit false

@[expose] public section

open scoped NNReal

class Helpers where
  /-- Radial floor, strictly bigger than rim. -/
  lo : ℝ
  /-- Lipschitz constant for the gate and horizon radial functions on each slice. -/
  L : ℝ≥0
  /-- Spacelike gate protecting a source patch. -/
  gate : RadGraph
  /-- Radial ceiling for both graphs, avoiding all feedback. -/
  cap : RadGraph
  /-- North-south model for the deep horizon. -/
  model : Graph.NSModel

class Passage where
  h : ℕ → Graph.Horizon
  repaired : ℕ → V 4 → Mat 4 4
  /-- Wave data for the exterior at the fold. -/
  fold : ℕ → (V 3 → Mat 4 4) × (V 3 → Mat 4 4)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed
