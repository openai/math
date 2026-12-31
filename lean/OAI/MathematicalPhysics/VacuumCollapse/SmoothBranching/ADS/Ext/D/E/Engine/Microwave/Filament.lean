module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Test

/-!
# Filament voltage

Optical response factors per cell and half (F D7). Convention:
all launches on unit "plus" polarizations, TT normalized as in
Gen.basis. spark uses the signed optical optic row.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Place Elastic.Symbol

variable [Request] [Design] [Forecast] [Zoom] {b : Book}
variable (a : Atlas b) (c : a.Cell) (d : Date b.page) (p : Pixel b.page)

/-- Calibrated pilot positions and weights. -/
def flock : Sample Part K :=
  Voltage.Surface.line (a.lines c (.root (.star d p)))

/-- Optical response on unit inputs. -/
def spark (k : Fin 2) : K :=
  (flock a c d p).optic (side dims k) 0

structure Filament : Prop where
  voltage (k) : Price (-b.i 9) (spark a c d p k) ∧ Low (b.i 9) (spark a c d p k)
  tiny (k) (I : Finset Part) (pos : 1 ≤ I.card) (sub : I ⊂ side dims k) :
    Low (b.i 9) ((flock a c d p).long I)
  sq (k) (I : Finset Part) (pos : 2 ≤ I.card) (sub : I ⊆ side dims k) :
    Low (b.i 9) ((flock a c d p).square I)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
