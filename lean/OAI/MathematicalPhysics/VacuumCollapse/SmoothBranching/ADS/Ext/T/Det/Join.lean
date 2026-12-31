module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Hidden

/-!
# Adjustment of the disk source in selecting the main glider

The main quiet metric is adjusted before solving at the main interface
(ADS). It is important how. In particular,
the substitute source of `Bridge.Hidden`, an ingredient we still
need for conservation during the main junction insertion,
must be updated to match. This interface records the new disk data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

open Bridge Ell Glide ZoomCalc

class Join [Request] [Design] [Forecast] [Block] [Ridge] [Loop]
    [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] [base : MainBase] where
  Sd : KFieldM
  gem : Gem Hidden.D (s 477) Sd Hidden.H
  price : Price (s 573) (Sd - Hidden.Sd1)
  g : MainBase.g = ice Sd Hidden.H

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
