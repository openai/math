module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ride
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob

/-!
# Launch on the wedge

Additional geometry interface for applying the WKB launch lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge ER Aug Set
open Source (Config)
variable {c : Config}

/-- The aligned operator (pullback components). -/
def eqn (p : Play c) := p.ice.eWave p.pull

/-- The aligned principal matrix. -/
def principal (p : Play c) (x : X 4) := (wp (p.pull x)).ell

/-- Conormal order used. -/
def depth (c : Config) : ℝ := c.r / 2

/-- Output regularity: well below the conormal order at the axis. -/
def level (c : Config) (cross : Bool) : ℕ∞ :=
  if cross then (c.r / 4 : ℕ) else ⊤

namespace Ride
variable (R : Ride)

/-- Away from the axis. -/
structure Dry (D : Drum) : Prop where
  apart : ∃ c > 0, Ev (∀ y ∈ R.core, c ≤ ‖D.rel y.2‖)
  rad : Ev (∀ y ∈ R.core, R.rad y = 1)
  low : Ev (∀ y ∈ R.core, y ∉ R.low)

/-- Near the axis. -/
structure Damp (D : Drum) : Prop where
  cove : Ev (∀ y ∈ R.ext, y.2 ∈ D.cove D.tail)
  bounded : ∃ C : ℝ, Ev (∀ y ∈ R.ext, ‖y‖ ≤ C)
  low : Ev (∀ y ∈ R.core, y ∈ R.low → D.v y.2 ≤ D.lo (D.θ y.2))
  tail : Ev (∀ y ∈ R.tail, y.2 ∈ D.strip ∧ R.rad y = D.ρ y.2)
  wt : R.wt = X.cons 0 (Wedge.wt D.b)

/-- Passage geometry on the wedge: crossing case at the axis,
or a passage away. -/
structure Pass (K : Scale) (p : Play c) (D : Drum) (r : Burst) (area : Set (X 4))
    (cross : Bool) : Prop extends R.Geometry K (principal p) r (depth c) area where
  arena : Ev (∀ y ∈ R.core, y.2 ∈ interior D.wedge ∩ D.punct)
  dry : cross = false → R.Dry D
  damp : cross = true → R.Damp D

end Ride

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
