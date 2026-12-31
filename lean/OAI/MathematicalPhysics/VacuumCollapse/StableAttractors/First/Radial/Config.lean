module

public import Mathlib.Basic.Real.Basic

/-!
# Parameters for the spherical family

See [V] C5.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false

/-- Choose a target regularity `N` and an upper bound on the rates.
The continuous path of seeds depends on this choice. -/
structure Config where
  N : ℕ
  κmax : ℝ
  pos : 0 < κmax

/-- Regularity with slack. -/
def Config.reg (cfg : Config) : ℕ := cfg.N + 30

/-- Index a member of such a path. -/
structure Seed where
  cfg : Config
  param : ℝ

abbrev Config.seed (cfg : Config) (t : ℝ) : Seed := ⟨cfg, t⟩
abbrev Seed.reg (s : Seed) : ℕ := s.cfg.reg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
