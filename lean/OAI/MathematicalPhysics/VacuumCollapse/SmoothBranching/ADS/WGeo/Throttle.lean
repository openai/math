module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# The primary width

Conversion between real-array data for optics and primary cell units.
Use the width in the unilluminated regular station solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section
noncomputable section

open scoped DiagGate
open Ultra ZoomCalc Wave

variable [Request] [Design]

section
variable [Block] [Loom] [Loft] [Cleared]

/-- Pace reads the primary width. -/
class Throttle [GaugeUp] : Prop where
  read : Reads (Cleared.x.u 0) GaugeUp.u

@[instance_reducible] def GaugeUp.track : GaugeUp :=
  ⟨rep (Cleared.x.u 0)⟩

section
attribute [local instance] GaugeUp.track

theorem Throttle.track : Throttle := ⟨Reads.rep _⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.WGeo.GaugeUp.track SmoothBranching.ADS.WGeo.Throttle.track
end

variable [GaugeUp] [ht : Throttle]

include ht in
theorem Throttle.ok (h : ExactPrice (Bb + Jj) (Cleared.x.u 0))
    (hp : 0 < Cleared.x.u 0) : GaugeUp.OK := by
  have lo : 0.99 * Bb < Bb + Jj := by price []
  have hi : Bb + Jj < 1.01 * Bb := by price []
  constructor
  simp only [← Block.zoom_eps, ← stepR_eq]
  exact (((Reads.mon _).ev_lt ht.read ((h.low.mon_lt_abs hi).trans_eq (abs_of_pos hp))).and
    (ht.read.ev_lt (.mon _) ((le_abs_self _).trans_lt (h.price.high lo).abs_lt_mon))).mono
      fun h => ⟨h.1.le, h.2.le⟩

end

@[diag_gate]
theorem GaugeUp.OK.gate [Blocks] [∀ [Track], GaugeUp] [∀ [Track], GaugeUp.OK] :
    DiagGate (fun [Diag] => @GaugeUp.OK _ _ _ GaugeUp.diag) :=
  (DiagGate.transfer GaugeUp.OK.bounds).mono fun h =>
    letI := GaugeUp.diag
    ⟨h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
