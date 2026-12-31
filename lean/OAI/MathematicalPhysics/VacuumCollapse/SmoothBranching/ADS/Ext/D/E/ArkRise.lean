module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Harbor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Candle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Plump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderForm

/-!
# Returning from axial reduction

Interface for taking a configuration satisfying the final axial
charges to a gauge and optical comparison homotopy, to be used to
exit a layer in the annular construction (`dann`). Includes the
promised payload for incidence tests in emission: a gauge with
its cast and, given the homotopy transport, an approximation to
the generating function with its cast.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Campaign Engine Place Ark

variable [Request] [Design] [Forecast] [Size]

namespace Ark
variable [Zoom]

/-- Separation and geometry accompanying the year pair and office here. -/
structure Tide (i : G.Issue) (z : Slip) (o : Office (port i)) (r : Purse) : Prop where
  y : r.y = i.y
  hall : r.h = i.h
  next : r.z = z
  page : i.y.page.Next z.page
  x : z.x = i.y.f
  dial : z.dial = i.y.nextDial
  merge : Cadence.Refine i.y.time i.h.mz .entered .merged
  healthy (a X) : Healthy ((o.oracle.venue a X).map KC.re)
  margin : i.h.Margin i.y.X i.y.x
  reef (X) : Fuzzy |i.h.level X| (10 * i.d.Hdiam) →
    |i.h.R X - 0.005| ≤ 0.00001

end Ark

class Rise [Socket] [Charter] : Prop where
  exit [Zoom] {i z o r b Y down} :
    Office.Honest i z o → Tide i z o r → Bat.Charged b z o.oracle.venue down → Harbor b z o Y →
    ∃ k c, ∃ t : Candle,
      Plump r o.oracle b.g k c ∧
      t.Emitted b z (fun X => (k 0 0 X).map KC.re) (fun p => (o.oracle.light .full 0 (k 0 0) p).re)
      ∧ ∀ p S, t.Wax i (fun X => (k 0 0 X).map KC.re) p S → ∃ s, F.Veil r c p s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
