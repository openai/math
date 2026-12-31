module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day.BellFestival
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day.BellTilted

/-!
# Phase dictionaries for activation

Contract for use in a stage.

* `Day.Plump`: lens and basic geometric ingredients.
* `Day.Catalog`: prisms, concert inclusions, masked inputs.
* `Day.Singles`: monochromatic phases and mode tests.
* `Day.CrestSet`: tilted and singular-frequency tests.
* `Day.Festival`: profiles and resolvers ready.

See also `Bell.WindowTheory` for simpler results
about windows and periods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell

set_option autoImplicit false

@[expose] public section

open ZoomCalc

class Theory : Prop where
  plump [Zoom] {d : Day} : d.Sound → d.Plump
  catalog [Zoom] {d : Day} : d.Sound → d.Catalog
  singles [Zoom] {d : Day} : d.Sound → d.Singles
  crests [Zoom] {d : Day} : d.Sound → d.CrestSet
  festival [Zoom] {d : Day} : d.Sound →
    ∀ {c I I₀} [Reps I I₀] {P : Pad I} {l},
      d.Visible c P l → d.Festival c P l

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell
