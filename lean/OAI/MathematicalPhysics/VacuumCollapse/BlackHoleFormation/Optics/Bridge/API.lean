module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.BridgeCore
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl.PulseRocketJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Defs

/-!
# Moving the radial edge

Two ingredients of the segment selection argument: realize the hypotheses of abstract
lens bifurcation, and give an initial regular model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter Topology Kerr
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- In addition see `CoreAPI` for basic Lens hypotheses. -/
class API : Prop where

  /-- Smoothly moving edges in a fixed cylinder give a template suitable for
  the genericity theorem, provided their variations control jets. -/
  fine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {U : Set (ℝ × E)} {F : (ℝ × E) × V 3 → ℝ} {c : Cyl} {M} :
    IsOpen U →
    (∀ p ∈ U, c.HasLens (fun n => F (p,n)) M) →
    (∀ p ∈ U, ∀ n, rad n = 1 → ContDiffAt ℝ 6 F (p,n)) →
    (∀ p ∈ U, JetControl.OnSphere 4 3
      (fun (v : E) n => fderiv ℝ F (p,n) ((0,v),0))) →
    Lens.Fine (fun p => c.lens (fun n => F (p,n))) U

  /-- Initial uniqueness and regularity: constant edge, exact Schwarzschild. -/
  seed {c : Cyl} {f M} {r : ℝ} :
    c.HasLens f M →
    (∀ z ∈ c.dom, c.g z = Model.g 0 z) →
    (∀ n, rad n = 1 → f n = r) →
    (c.lens f).Clear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge
