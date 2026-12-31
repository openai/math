module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core

/-!
# Far field

A wire for renewing the compact equations. At the far exposures we
update both a metric field and a reference optical graph; compare ADS,
"Renewal of compact equations". These versions are local to a
stage and available after seeing the incoming state.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Stage

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

/--
Fifth-pass proposal on the far side.

`g` is an updated bed (to use together with another proposal on
the near side). `heat` is **added** to the reference graph.
The far-side construction is only in the main lane; elsewhere use
trivial values. Assertions travel separately.
-/
class Far where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    K → (Fin 4 → K) → Matrix (Fin 4) (Fin 4) K
  heat [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    K → Plate.Fn K

/--
A marker to maintain sharp support for the optical comparison,
produced later in the same stage (already at the specialization used
for carryover).
-/
class FarMark where
  far [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Plate.Fn K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
