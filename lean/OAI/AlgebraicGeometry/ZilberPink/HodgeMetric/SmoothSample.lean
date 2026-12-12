module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Variation

/-!
# Smooth sample

For normalization of estimates we use a polarization
with largest entry of norm one (assuming nonzero rank).

Credits as PeriodVariation.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}

open OAI.NumberTheory.Transcendence.MumfordTate.Spec
variable {n : Type} [DecidableEq n] [Fintype n]

def volumeUnit (Q : Mat n) : ℝˣ :=
  if h : ‖Q‖ = 0 then 1 else Units.mk0 ‖Q‖ h

/-- Normalized pairing. -/
def normedPair (Q : Pairing n) : Pairing n where
  Q := ((volumeUnit Q.Q)⁻¹.val) • Q.Q
  herm := Q.herm.smul (by exact star_trivial _)
  isUnit := Q.isUnit.smul (volumeUnit Q.Q)⁻¹
  L := Q.L

namespace PeriodVariation

variable (V : PeriodVariation B n)

/-- Variation for smooth sampling. -/
def vine : PolarizedFamily B n where
  toArithmeticSystem := V.toArithmeticSystem
  F := V.F
  pair := normedPair V.pairing

end PeriodVariation
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
