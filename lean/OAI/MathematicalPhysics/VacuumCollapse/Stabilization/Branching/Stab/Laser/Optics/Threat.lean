module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import Mathlib.MeasureTheory.Measure.Hausdorff
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

/-!
# Protected webs

Thin sets in the central chamber which constrain the laser lane selection
(Ho, in particular Ho2: transmission of markings). Besides echo-periodic
compactness and Hausdorff thinness, the crucial requirement is
*transverse* approach with respect to the red ray, i.e. no tangency to
its characteristic hyperplane, uniformly in red time.

The green web protects legacy marks, including bridge trajectories; we want
it to miss the lanes even before retuning the marks (except on red itself).
We want bridge-clearance even in fixed neighborhoods of bridges. The port
web is used to transfer witnesses to targetability; we only want it to
avoid small neighborhoods of the new laser nodes.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab

open MeasureTheory

structure Threat where
  green : Set (V 4)
  bridge : Set (V 4)
  port : Set (V 4)

structure Web (P : ℝ) (U : Set (V 4)) : Prop where
  closed : IsClosed U
  thin : μH[2] U = 0
  bounded : Bornology.IsBounded (sp '' U)
  period : ∀ ⦃x⦄, x ∈ U → ∀ k : ℤ, x + tx (k * P) 0 ∈ U

structure Threat.Valid (P : ℝ) (red : ℝ → V 3 × V 3) (w : Threat) : Prop where
  green : Web P w.green
  bridge : Web P w.bridge
  port : Web P w.port
  sub : w.bridge ⊆ w.green
  contains : ∀ t, tx t (red t).1 ∈ w.green
  off : ∀ t, tx t (red t).1 ∉ w.bridge
  trans : ∃ δ : ℝ, 0 < δ ∧
    ∀ t x, tx t x ∈ w.green → ‖x - (red t).1‖ < δ →
      δ * ‖x - (red t).1‖ ≤ |(red t).2 ⬝ᵥ (x - (red t).1)|

class Threats where
  threat : Cal.Env → Threat

class ThreatOK [Requested] [Port.Control.Base] [Threats] : Prop where
  valid {e} : Requested.valid e →
    let s := (Port.Control.Base.show0 e).site.shell
    (Threats.threat e).Valid s.P s.red

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
