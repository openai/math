module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalGroup
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Plots

/-!
# Plots on groups.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Analytic

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Plot

scoped instance {n : Type} [Fintype n] [DecidableEq n] :
    Plots (GL n ℂ) :=
  Plots.induced (fun g => fun i j => g.val i j)

end Plot
