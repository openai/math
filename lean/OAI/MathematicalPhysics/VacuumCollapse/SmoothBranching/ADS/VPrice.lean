module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice

/-!
# Slot price tactic with vector norms

See `SmoothBranching.Ultra.VPrice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

open Lean.Elab Tactic

/-- `price` with vector and matrix norms as in `avprice`. -/
scoped elab &"vprice" "[" hs:term,* "]" : tactic =>
  Ultra.VPrice.eval priceOptions false hs.getElems

/-- As `vprice` but use difference bounds where possible. -/
scoped elab &"vprice!" "[" hs:term,* "]" : tactic =>
  Ultra.VPrice.eval priceOptions true hs.getElems

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
