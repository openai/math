module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand

/-!
# Mixed junction bands

For solving at a radial junction we use soft and hard fields together
(cf. ADS jbelt). `Lit` fields use mixed bands:

* On hard charges the usual pitch-centered ratio condition.
* On soft charges, angular regularity of width `n` at fixed adjusted radius
  (normal coordinate divided by ξ). Radial regularity at a range of widths:
  broadly, ratio discs at the nearest site.

The soft assertion is local to the sleeve; useful when multiplying by,
e.g., globally extended coefficients from a station chart.

The slope `.095 * w` leaves room in the widths for matching station
and wake coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

namespace Params

variable (p : Params)

/-- Cost such that `α` has exactly this price. -/
abbrev peel := p.fy ((1 - p.β) / 2)

/-- Minimal radial cost used in the mixed band. -/
abbrev sill := p.bandN + p.fy (0.095 * p.w) - p.peel

/-- A radial fee `r` to test at adjusted radius `d`, with site set `Z`.
Fee in full price units.

At a site we use `bandN`; out into its flanks, ratio widths.
There is also a distance-to-origin condition on the width, effective
beyond the site region. -/
structure Rad (Z : Set K) (d : K) (r : ℝ) : Prop where
  sill : p.sill ≤ r
  far : Low (r - p.fy (0.05 * p.w)) (1 + |d|)
  site (h : Price (-p.pitchR) d) (z : K) (hz : z ∈ Z) : Low (r - p.bandN) (1 + |d - z|)

/-- A broad junction sleeve in normal or adjusted-normal coordinates. -/
def garth : Set K :=
  {x | Price (p.fy (0.1 * p.w)) (p.α * x)}

end Params

namespace Stage

variable {A T : Type}
variable (s : Stage)

/-- Zero-section in adjusted-normal coordinate and circuit parameter. -/
def nook (z : K × K) : K4 :=
  section4 (z.1 * s.ξ z.2) z.2

/-- Soft width test at adjusted radius `d` for radial fee `r`. -/
def LitAt [Arcs A] (d : K) (r : ℝ) (f : K4 → A) : Prop :=
  ∀ t, Hol (f ∘ s.nook) (disc r d ×ˢ disc s.bandN t)

/-- A field at a label, in a mixed band. -/
structure Lit [Arcs A] [Reps A T] [Zero A] [SMul KC A]
    (Z : Set K) (l : Label) (f : K4 → A) : Prop where
  reg : Reg f
  flo : Flo l f
  hard : l.q ≠ 0 → s.hard l f
  soft : l.q = 0 → ∀ d r, d ∈ s.garth → s.Rad Z d r → s.LitAt d r f

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
