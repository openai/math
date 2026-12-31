module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Geometry for ideal transmission (Kit.2 / Kit.3)

A district is a line, a surrounding region, and open cones of directions.
Cell polygons can travel in this district. In particular, `District.Ok`
supplies null velocities giving the line velocity by convex combination.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

structure District where
  line : ℝ → X 3
  region : Set (X 4)
  /-- Allowed spatial momenta (of future null vectors). -/
  corridor : X 4 → Set (X 3)
  /-- Spatial momenta for poles (in **forward** orientation). -/
  rulings : X 4 → Set (X 3)
deriving Inhabited

namespace District

def vel (g : Mat 4) (p : X 3) : X 3 :=
  Ray.clock g 0 p • X.tail (Ray.vel g 0 p)

variable (D : District)

def event (t : ℝ) : X 4 := X.cons t (D.line t)

structure Cones (c : X 4 → Set (X 3)) : Prop where
  isOpen : IsOpen {z : X 4 × X 3 | z.1 ∈ D.region ∧ z.2 ∈ c z.1}
  nonempty (x : X 4) : x ∈ D.region → (c x).Nonempty
  ne (x : X 4) : x ∈ D.region → 0 ∉ c x
  smul {x : X 4} {p : X 3} {r : ℝ} :
    x ∈ D.region → p ∈ c x → 0 < r → r • p ∈ c x

structure Ok (G : X 4 → Mat 4) : Prop where
  smooth : ContDiff ℝ 1 D.line
  line (t : ℝ) : D.event t ∈ D.region
  isOpen : IsOpen D.region
  corridor : D.Cones D.corridor
  rulings : D.Cones D.rulings
  connected (x : X 4) : x ∈ D.region → IsPreconnected (D.corridor x)
  velocity (t : ℝ) :
    ∃ p ∈ D.corridor (D.event t), ∃ q ∈ D.corridor (D.event t),
      (∀ c : ℝ, q ≠ c • p) ∧
      ∃ a ∈ Set.Ioo (0 : ℝ) 1,
        a • vel (G (D.event t)) p + (1-a) • vel (G (D.event t)) q = deriv D.line t

end District

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
