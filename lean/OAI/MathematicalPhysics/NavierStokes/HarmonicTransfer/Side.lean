module

public import Mathlib.Tactic.DeriveFintype

/-!
A common type for notation with two interfaces around a cylinder.
-/

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
namespace HarmonicTransfer

set_option backward.isDefEq.respectTransparency false in
/-- Which vacuum/which interface with the layer? -/
inductive Side
  | inner
  | outer
  deriving DecidableEq, Fintype, Repr

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
