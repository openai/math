module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Config
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppend

/-!
# Velocity averaging with quantitative gain

Definitions for the velocity averaging estimate proved in
`First.Reduction.Velocity` (Vlasov moment regularity).
Think homogeneous/scale-invariant, with `len` Euclidean radius,
`y` splitting into space-time `x` and fiber momentum.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity

set_option autoImplicit false

/-- Momentum restricted to an annulus in the fiber over nonzero `x`. -/
@[expose] def shell : Set (X (4+3)) :=
  {y | len y.snd ∈ Set.Icc (len y.fst) (2 * len y.fst)}

/-- The base part of transport there has physical null velocity,
normalized by its time component and scaled up by `len x`. -/
@[expose] def Horizontal (g : Met) (v : X 7 → X (4+3)) : Prop :=
  ∀ y ∈ shell, y ≠ 0 →
    let w := Ray.vel (g y.fst) 0 y.snd
    len y • (v y).fst = (len y.fst / w 0) • w

/-- First-order derivative along the given field, weighted by radius. -/
@[expose] def transport (v : X 7 → X 7) (f : X 7 → ℝ) : X 7 → ℝ :=
  fun y => len y * fderiv ℝ f y (v y)

/-- Normalized fiber integral. -/
@[expose] def moment (f : X 7 → ℝ) : X 4 → ℝ :=
  fun x => (len x)⁻¹ ^ 3 * ∫ w : X 3, f (X.append x w)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity
