module

public import OAI.Tactic.RelationalAlgebra.Front.Derive
public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Registry
public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Jobs

/-!
# Checking the finite derivation

The generated module `Sixfold.Cut.Jobs` proves the column equations
and discharges the scalar conditions of `Sixfold.Cut.Registry`. Here the
forward derivation applies those rules to obtain the cut obstruction.
-/

ra_instance OAI.Geometry.PlaneColoring.Sixfold.Cut.Instance
  using OAI.Geometry.PlaneColoring.Sixfold.Cut.Jobs "Sixfold/instance"

ra_forward OAI.Geometry.PlaneColoring.Sixfold.Cut.derived
  using OAI.Geometry.PlaneColoring.Sixfold.Cut.Instance
  OAI.Geometry.PlaneColoring.Sixfold.Cut.Jobs "Sixfold/forward"
