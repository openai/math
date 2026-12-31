module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickSpec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerPof

/-!
# A station equipped with auxiliary actuators

Summarized contract used when preparing the through-launch machinery.
Here `Desk` carries Cartesian station data; the weight conditions are
in both chambers. `Media` is used for the forward construction,
`Shut` for recognizing a negligible gauge error, `Safe` for obtaining
no gauge error, `Hush` for a rough-input estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk

set_option autoImplicit false

@[expose] public section

open Brick Ultra Cyl

structure Boxed (D : Desk) (B : Hy Box) : Prop where
  std : Std 1 B
  playing : Ev (B.Playing D.p)
  media : Media D.K D.p D.d D.base B
  shut {G : Hy Fabric} {R : Bool → Hy (V 4 → ℝ)} :
    D.Gust G R → D.WeightOK R → Cuff B R → Shut D.K D.p D.d G B
  hush {G : Hy Fabric} {R : Bool → Hy (V 4 → ℝ)} :
    D.GustLow G R → D.WeightOK R → Cuff B R → Hush D.p D.d G B
  safe {G : Hy Fabric} {R : Bool → Hy (V 4 → ℝ)} :
    D.GustLow G R → D.WeightOK R → Cuff B R → Ev (IsCd 500000 G) →
      Ev (Safe D.p D.d G B)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk
