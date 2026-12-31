module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords

/-!
# Launch slabs

Our convention for "early" slabs fixes the initial data time τ to zero.
The slabs approach the tip at τ going to +∞ in one chart, t going
to −∞ in the other. At every overlap event of the exterior slab, we
already have interior slab data **away** from the initial face;
thus the simple agreement condition in `GoodEarly`.

Also, in describing a region meeting the initial face, we can
give exterior coordinates to part of the interior slab even a
little beyond the overlap, by transition. As in `Good`, `both`
goes down to radius 0.45 for control of the clock there.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

/-- Rectangular slabs. -/
def slab (I : Set ℝ) : Set (X 4) := {x | x ∈ tube 1 ∧ x 0 ∈ I}

/-- The cylinder times used for a launch. -/
def early : Side → Set ℝ
  | .inner => Set.Ici 0
  | .outer => Set.Iic 0.49

/-- Good cylinder metric on the launch rectangles.
On the exterior overlap within the early slab we always have
interior time strictly positive; agreement may be stated using
either representative point. -/
structure GoodEarly (k : ℕ∞) (g : Pair) : Prop where
  good : ∀ s, ∀ x ∈ slab (early s), GoodAt k (g s) x
  agree : ∀ x ∈ over, x 0 ≤ 0.49 → g .outer x = pullMetric (cross .outer) (g .inner) x
  both : ∀ x ∈ slab (early .inner), 0.45 ≤ rad x → SwitchTime (g .inner) .inner x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
