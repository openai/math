module

public import Mathlib.Basic.Real.Basic

/-!
# Calibration scale parameters (finite)

Groups some of the numerical parameters used between the Rig and Stab constructions.
Order as in Za2, Hc1.2. These are ordinary naturals and reals so e.g. the proof of
the analogue of Xo3 can be done for fixed parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

/-- Shared numerical parameters. -/
structure Turf where
  /-- Reserve, final requests. -/
  W : ℕ
  M : ℕ
  /-- Auxiliary geometry order. -/
  G : ℕ
  /-- Integer part of `1 / α`. -/
  a : ℕ
  /-- Bridge rate request. -/
  Λ : ℝ
  /-- Playback reserve. -/
  B : ℕ
  /-- Optical order. -/
  J : ℕ
  /-- Minimum playback moments. -/
  L : ℕ
  /-- Odd integer, just above the desired `s`. -/
  S : ℕ
  /-- Extra moments in built-in tape, requested after `S`. -/
  μ : ℕ
  deriving Inhabited

def Turf.α (θ : Turf) : ℝ := (θ.a + 0.5 : ℝ)⁻¹

/-- Manuscript parameter S, not exactly the realized `s`. -/
def Turf.Splan (θ : Turf) : ℝ := θ.S - 0.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
