module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RecoveryAPI

/-!
# Stabilized height conclusions
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Conclusions of stabilization about energy. The last field means the full conclusions
(including local interpolation) are guaranteed when arbitrarily small finite-energy bumps
are available, as in the phase applications. -/
structure HasHeightLaw (h : ℝ → Profile G → ℝ≥0∞) (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop where
  lsc (w : ℝ) : LowerSemicontinuous (h w)
  recover (w : ℝ) : JordanRecoverable w (h w)
  affine : HasAffineHeight h E
  semienergy : Semienergy E
  isEnergy : HasTinyBumps E → IsEnergy E

end OAI.NumberTheory.Langlands.ArithmeticIntersections
