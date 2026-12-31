module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Configuration for stock stations

The configuration is independent of the period and rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Configuration parameters shared by the constructions.

Typical hierarchy (see `Second.Ready`):
`1 ≪ M ≪ count ≪ N ≪ D ≪ r`.

* `M`: preliminary parameter ([V] B1.2)
* `count`: patch budget
* `N`: alignment order
* `D`: subtraction depth
* `r`: nominal Sobolev index
-/
structure Config where
  M : ℕ
  N : ℕ
  count : ℕ
  r : ℕ
  D : ℕ

namespace Config

/-- Common angular weight (with half-integral inverse). -/
def α (c : Config) : ℝ := ((c.N : ℝ) + 1 / 2)⁻¹

/-- Jet regularity budget (not the later manuscript W). -/
def W (c : Config) : ℕ := 1000 * c.D

/-- Number of vanishing moments requested in profiles. -/
def moments (c : Config) : ℕ := 10 * c.D

end Config

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
