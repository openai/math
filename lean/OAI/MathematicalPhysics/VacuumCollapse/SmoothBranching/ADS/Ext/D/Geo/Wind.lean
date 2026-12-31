module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Coil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreeze

/-!
# Measuring pitch on a short chord

In the annular actuator construction (ADS dann), velocity geometry for
optical exclusion arguments, here along actual rays. In the adapted
meridian null frame, we see pitch in the component along the axis, and
to second order in the component along the other null vector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide DSL
open scoped Matrix

section
variable [Zoom]

/-- Velocity data for one passage through a position. We measure velocity in
the direction of chart time and in pocket units. Hence the sign. -/
structure Windage (c : Coil) (u v : Vec K) : Prop where
  pitch :
    ∃ η : Vec K, Price (0.5 * c.pitch) (η - ![1, c.k^2/2, -c.k, 0]) ∧
      let π := c.d.pi
      v = (Meridian.sign c.rev : K) •
        (mer c.b u false *ᵥ ![η 0, π^2 * η 1, π * η 2, π * η 3])
  time : 1 ≤ |v 0|
  price : ExactPrice 0 v
  leading : High 0 (v - (Meridian.sign c.rev : K) • (mer c.b u false).col 0)
  speed (ξ : Vec K) {w : ℝ} :
    let q := (mer c.b u false)ᵀ *ᵥ ξ
    ExactPrice w (q 0) → High (w - 2*c.pitch) (q 1) →
    High (w - c.pitch) (q 2) → High (w - c.pitch) (q 3) →
    ExactPrice w (ξ ⬝ᵥ v)

/-- Extent of illumination. -/
structure Gust (c : Coil) (x : Vec K) : Prop where
  lower : c.taper.lo < c.b.level x
  bottom : -0.2 * c.diam ≤ c.b.level x
  upper : c.b.level x ≤ (Signals.M c.roof + 0.01) * c.diam
  price : Price (2 * c.fee) (c.b.level x)
  band : ∃ u ∈ c.b.pocketBand, c.b.pocketChart u = x
  read {u} : u ∈ c.b.pocketBand → c.b.pocketChart u = x → u 2 = c.b.level x

structure Weathercock (c : Coil) (f : Wing K) : Prop where
  pad {x} : 0 < f.chart.pad x → Gust c x
  gust {a} : 0 < f.chart.light a → Gust c (f.chart.pos a)
  band {a} : 0 < f.chart.light a →
    ∃ u ∈ c.b.pocketBand, c.b.pocketChart u = f.chart.pos a
  windage {a u} : 0 < f.chart.light a → u ∈ c.b.pocketBand →
    c.b.pocketChart u = f.chart.pos a →
    Windage c u (c.b.pocketUnit⁻¹ • difZ f.chart.pos a (0, 1))

end

class Wind : Prop where
  breeze [Zoom] {c : Coil} (h : c.Tuned) (t z : K) :
    Weathercock c (Breeze.wing (.az t z) c.wing)

theorem Coil.Tuned.weathercock [Wind] [Zoom] {c : Coil} (h : c.Tuned) :
    Weathercock c c.wing := by
  simpa only [Rotate.Iso.az_zero, Breeze.wing_ident] using Wind.breeze h 0 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
