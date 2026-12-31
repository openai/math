module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase

/-!
# Two-cylinder periodic geometry data (V B2, E3; Stock)

`CoreModel` is the common purely geometric data for the starting primitive
metric and subsequent stations. This file fixes only field names; predicates
are separate.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Cyl

/-- Two-cylinder metric, marked ray and horizons. -/
structure CoreModel where
  /-- Echo period in τ (interior) and t (exterior). -/
  L : ℝ
  /-- Rescaled metric in packed components. -/
  g : Side → ER.TenF
  /-- Marked ray and rates. -/
  mark : Mark
  /-- The inner horizon H, outer horizon C. -/
  H : Side → Horizon

namespace CoreModel

/-- Rescaled metric in geometric (matrix) notation. -/
abbrev G (m : CoreModel) : Pair := fun s => ER.tensor (m.g s)

/-- Marked rates (κ, b₁, b₂, ω). -/
abbrev v (m : CoreModel) : Rates := m.mark.v

/-- Critical exponent. -/
abbrev s (m : CoreModel) : ℝ := m.v.s

end CoreModel

/-- Metric regularity on both cylinders. -/
def CoreModel.Reg (m : CoreModel) (k : ℕ∞) : Prop :=
  ∀ s, COn k (m.g s) (tube 1)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
