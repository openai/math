module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Finite-order jet arithmetic with slot handling

Like `ajprice`, with `price` for the arithmetic obligations.
Documentation: `SmoothBranching.Ultra.JPrice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public meta section

/-- Like `ajprice`, with `price` for arithmetic side conditions. -/
scoped syntax &"jprice" ppSpace "[" term,* "]" (&" via " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| jprice [$hs,*] $[via [$eqs,*]]?) =>
    Ultra.JPrice.evalWith priceOptions hs.getElems ((eqs.map (·.getElems)).getD #[])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
