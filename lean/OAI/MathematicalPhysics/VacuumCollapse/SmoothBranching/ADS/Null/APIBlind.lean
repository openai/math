module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICritical

/-!
# Sharper localization for the soft term

It suffices that a test is blind to quite narrow bandwidths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra RM Years Action MeasureTheory

variable [Request] [Design] [Scene] [Pace]

def NarrowBlind [Span] (i : HPane) (t : Hy RunField) : Prop :=
  ∀ y : Hy RunField, Leak.Bw N (P (mark i) * N ^ (-0.8 : ℝ)) y →
    coarse.Little ‖cbra t y‖ 1

class BlindAPI [Kit] [Potentials] : Prop where
  blind [Span] [GoodSpan] {i : HPane} {x y t : Hy RunField}
      (hx : Player i x) (hy : Player i y) (ht : Player i t) (hb : NarrowBlind i t) :
    coarse.Little ‖softTerm x y t‖ 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
