module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.TestVoltage

/-!
# Voltage tests on a star (optical) packet

Two surface tests, one per incident half. They challenge the optical
circuit at fixed polarization, with denominators cleared. Compare
ADS dann and F D3, D7.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Place Place.Voltage Elastic.Symbol

/-- Incident half or complement. -/
def side (d : Dim) (k : Fin 2) : Finset d.Part :=
  if k = 0 then d.half else d.halfᶜ

variable [Request] [Design] [Quill]

def slide [Zoom] : Surface .star 2 :=
  fun k => MvPolynomial.map (algebraMap ℝ K) (Quill.optic (side dims k) 0)

class TestLaw : Prop where
  valid [Zoom] : Surface.Valid slide
  low [Forecast] [Zoom] (b : Book) (q : dims.Coord .star → K)
      (h : Surface.Tuned slide b q) (k : Fin 2) :
    Low (b.i 9) (MvPolynomial.eval q (slide k))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
