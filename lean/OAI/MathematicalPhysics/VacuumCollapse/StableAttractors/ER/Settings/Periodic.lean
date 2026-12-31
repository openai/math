module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings

/-! # Periodicity of base settings -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings

set_option autoImplicit false

/-- Base settings periodic, up to a constant offset in log scale. -/
structure Periodic (s : Settings) (L : ℝ) : Prop where
  Lambda : s.Lambda = 0
  ell : ∃ d : ℝ, ∀ x, shift L s.ell x = s.ell x + d
  conn : shift L s.conn = s.conn
  T : shift L s.T = s.T
  b : shift L s.b = s.b
  f : shift L s.f = s.f

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings
