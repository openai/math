module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Pocket

/-!
# Pullback pockets

The compact-support situation, i.e. the global coefficients also
determine the local coefficients.
-/

@[expose] public section
open Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket

variable {S : Site} {T : Bool → Site}

structure Pulling (F : Pocket S T) (r : ∀ v, Geom (T v) S) : Prop where
  base (v : Bool) : (F.res v).base = r v
  bijective (v : Bool) (x : (T v).pt) : Bijective ((F.res v).app x)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket
