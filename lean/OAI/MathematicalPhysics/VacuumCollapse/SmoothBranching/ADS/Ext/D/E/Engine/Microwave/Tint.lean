module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Blink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Blink prerequisites at a packet calendar
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Place

theorem pane [Request] [Design] [Forecast] [FrameTheory] [Zoom]
    {b roll} {s : Sprite b roll} {o tests} {a : Atlas b}
    (h : a.Record s o tests) :
    Pane a where
  pos := h.tariff.f
  angle := h.tariff.a_low.mono (by rw [h.ready.width, Book.fare]; eprice [b.yr.pos])
  cash := h.tariff.cash_low.mono (by eprice [b.yr.pos])
  venue := h.toVenue
  alpha := h.view.α
  beta := h.view.β
  curve := h.view.κ
  scale := h.view.A
  slip c j _ w ξ u := by
    have g := h.meter.read j ξ w
    have slip := g.slip
    rw [mul_comm _ a.lamp.L] at slip
    refine ⟨slip.mono (by linarith only [h.tariff.d]), ?_⟩
    rw [mul_comm _ (a.lensAt c).C]
    refine g.drift (g.vert ?_)
    rw [unitZ_set_k] at u
    exact Price.one.of_abs_le (by rw [abs_of_nonneg u.1, abs_one]; exact u.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
