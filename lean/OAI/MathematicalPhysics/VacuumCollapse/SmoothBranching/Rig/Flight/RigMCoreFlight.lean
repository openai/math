module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreFlightDefs

/-!
# Geometric input for the optical placement construction

See Mj2, Ml2, Xc4. We encode conditions on rays as tests at
physical (Cartesian puncture-coordinate) scale. In particular,
we use a future stop (latitude cap) and exponentially controlled
tails to the past; this convention will work across placements,
including placements in E.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight

set_option autoImplicit false

open Bichar Set
open scoped Matrix Matrix.Norms.Elementwise

structure Good (c B ν : ℝ) (g : Met) (h : Half) (x : V 4) (p : V 3) : Prop where
  past : h = .past → ∀ q ≤ x 0, Segment c g h x p q
  future : h = .future → ∃ q,
    Segment c g h x p q ∧ (q - x 0) ≤ B * rad x ∧ q / rad (pos g x p q) = c
  bounds : ∀ q, Segment c g h x p q → Bounds B ν g x p q

structure Cone (c B ν : ℝ) (g : Met) (h : Half) (x : V 4) (p : V 3) : Prop
    extends Good c B ν g h x p where
  lens : ∀ q, Segment c g h x p q → Lens B ν g x p q

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight
