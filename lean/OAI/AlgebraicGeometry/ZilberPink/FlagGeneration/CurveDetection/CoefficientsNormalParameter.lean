module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BoundaryMap
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineBoundary
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsEvaluationMaps
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedMap

/-!
# Evaluation maps preserve the normal parameter
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

variable {A : EvaluationMaps D H} {n : Type} [DecidableEq n] [Fintype n] {N : ℕ}

abbrev bedCoast (Y : BoundaryPair E ι) : Coast Y.D Y.U where
  F := Y.H
  base := Y.base
  loc := Y.loc
  t := Y.X none
  smooth := Y.edge.smooth
  zero := Y.edge.zero
  away := Y.edge.away

def EvaluationMaps.arrow (A : EvaluationMaps D H) : D.coast.Arrow (bedCoast Y) where
  face := A.bay
  full := A.cast
  out := pass A.main
  t := A.slope
  base := A.base
  loc := A.loc
