module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Flown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# Geometry budget for emission

Entrance validity for the parameters in ADS demit. Includes the small width charge
`geo` on the annulus and moving glider coordinates. Also timing and integer choices.
`net` widens radial costs off an angular aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Ultra

variable [Request] [Design] [Forecast] [Zoom]

/-- Small width budget for geometry. -/
abbrev geo (y : Slip) := y.x / (y.page.v 245 : ℝ)^80

/-- Price of the aperture unit. -/
abbrev Chance.dfee (c : Chance) : ℝ := c.f / c.m.v 244.8

structure Chance.Valid (c : Chance) : Prop where
  time : ∃ l, c.y.Timing l
  regular : c.b.Regular (geo c.y)
  flown : c.b.Flown (geo c.y)
  link : ∃ raw, c.b.Link raw
  mz_pos : 0 < c.mz
  mz_int : IntK c.mz
  mz_price : Price (-(geo c.y)) c.mz
  G_lo : mon (-c.ω) ≤ c.G * c.mz * c.b.cu c.b.pdag
  G_hi : c.G * c.mz * c.b.cu c.b.pdag ≤ 2 * mon (-c.ω)
  G_int : IntK c.G
  net_bounds (Y) : 0 ≤ c.net Y ∧ c.net Y ≤ 1
  net_one {Y} : c.d.Ap c.b 510 Y → c.net Y = 1
  net_zero {Y} : ¬ c.d.Ap c.b 505 Y → c.net Y = 0
  net_width : UniformZ c.dfee c.net
  net_turn (Y) {t} : Turn t → c.net (Y + c.b.a * t) = c.net Y

abbrev Frame.Valid (p : Frame) := p.toChance.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
