module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Statement

/-!
# Tate for divisors on surfaces
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

class FinishSurface : Prop where
  theoremB : SurfaceDivisor

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
