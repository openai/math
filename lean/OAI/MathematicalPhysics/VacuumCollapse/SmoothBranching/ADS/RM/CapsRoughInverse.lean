module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs

/-!
# Inverting in the smooth algebra

An order-zero smooth operator with an inverse bounded on the full Sobolev
scale also has a smooth inverse. This is an addition to the basic
`RoughAPI`: it gives access to the general inverse-rule argument which is
also used for the special small-norm case there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section

open Micro Ultra

class SmoothInverseAPI : Prop where
  inverse [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget}
    {X : Hy (COp I J)} {Y : Hy (COp J I)}
    (hx : Smooth b 1 0 X) (hy : Shift b 1 0 .F .F Y)
    (hxy : Ev (X ⊚ Y = 1)) (hyx : Ev (Y ⊚ X = 1)) :
    Smooth b 1 0 Y

namespace Smooth
export SmoothInverseAPI (inverse)
end Smooth

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
