module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineCoordinates
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothBoundary

/-!
# Boundary of a family in Möbius coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter _root_.Topology Tangent

namespace MobiusBoundary

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {P : Plain E ι} (D : MobiusBoundary P)

abbrev coast : Coast P.H D.out.total.H where
  F := D.full.total.H
  base := D.origin
  loc := D.letIn
  t := D.t
  smooth := D.edge.smooth
  zero := D.edge.zero
  away := D.edge.away
