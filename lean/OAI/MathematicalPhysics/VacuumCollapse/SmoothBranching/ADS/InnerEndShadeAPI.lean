module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalVariationDefs

/-!
# Shade theorem

A compact weakly trapped surface cannot signal the wall.
This uses only a development, with no completeness condition on the wall;
compare ADm2 “Visibility”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
public section

open Set

class ShadeAPI : Prop where
  hidden {X : Universe} {P : Mfd 2} {i : P → X.M}
      (hd : X.Dev) (ht : X.g.WeakTrap X.phys P i) :
    Disjoint (range i) X.visible

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
