module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch.Channel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFloor

/-!
# Critical approximation below leakage floor

A corollary for the use of the reversal within the bootstrap recovery
(ADS Y). Packages the critical action inputs for the local representative,
including the gain where it is needed. See also `Channel`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet]
  [Vessel] [Bench] [Cargo] [Tow] [Action.Kit] [RakeData] [Null.Tie]

class Light : Prop where
  simple [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp]
      {i : HPane} {z : Hy RunField} (hz : Representative i z) :
    Null.Stellar i ((allowance (mark i))⁻¹ • z) 1
  hot [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp]
      {i : HPane} {z : Hy RunField} (hz : Representative i z) (hi : Hot i) :
    Null.Stellar i ((allowance (mark i))⁻¹ • z) (N ^ (-eps))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch
