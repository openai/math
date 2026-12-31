module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamLife
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life

open scoped Names

open_stabilization_methods

/-!
# Initial-slice variant in the Life interface

As `LifeAPI.source` but only needs zero data locally.
-/

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

class NearAPI [Cusp.Engine] [Tracks] : Prop where
  source {θ : Turf} {τ : Take θ} {fb : Bool} {s : Song θ} {U : Set (V 4)} {ε a z : ℝ}
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start fb a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (rates : s.rates = 0)
    (tape : s.tape = 0)
    (roomy : Wedge.Roomy ε U)
    (pos : 0 < ε)
    (tip : τ.tip.tip a ∈ closure U)
    (ic : (τ.slice a s).slots = 0 ∧
      ∀ᶠ x in nhds (sp (τ.tip.tip a)), tx a x ∈ closure U →
        (τ.slice a s).pair.1 x = 0 ∧ (τ.slice a s).pair.2 x = 0)
    (force : ∀ᶠ x in nhds (τ.tip.tip a),
      x ∈ closure U → x 0 ∈ Icc a z → s.force.uncurry x = 0) :
    Bare τ s a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life
