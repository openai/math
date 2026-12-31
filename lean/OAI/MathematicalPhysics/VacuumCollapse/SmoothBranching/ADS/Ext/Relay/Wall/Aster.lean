module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Roof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Slab

/-!
# Split inequalities

Compare the radial heights for the wall and bridge. For the two
roofs we want an ordering in part of the range of latitudes.

For a wall location meeting the high part of the bridge, we
localize around the two split latitudes. Crucially, if near an
aperture edge we have clearance from the split itself, on a side
that tells us which way to move into the wall aperture.

All bounds here allow taking `p` sufficiently small.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

namespace Aster

open Set Bridge

variable [Zoom]

/-- Reference height on the bridge. Argument: vertical cosine. -/
def top (z : K) := ridgeK 0.24 (crownYK z)

/-- Consequences near the bridge crossing. The last two clauses
concern the signed latitude gap near the two aperture sides. -/
structure Turnout (p : K) (w : Copy) (a t y g : K) : Prop where
  window : y ∈ Icc 0.565 0.571
  travel : |t| ∈ Icc 0.99 1.01
  heightRate : |radialDot p w a t| ≤ 0.142
  vertRate : 0.82 ≤ |a.cos * t.sin| ∧ 0 < a.cos * t.sin * t
  near : |y - g| ≤ 0.0005
  low : a ≤ 0.4*p → 2*p ≤ |y - g| ∧ (y - g) * t < 0
  high : 0.8*p ≤ a → 2*p ≤ |y - g| ∧ 0 < (y - g) * t

/-- Meeting one of the splits as far as the crossing inequalities. -/
def Meets (r : ℝ) (w : Copy) (a t y : K) : Prop :=
  ∃ g, (g = K.real (y1 r) ∨ g = K.real (y2 r)) ∧ Turnout (K.real r) w a t y g

/-- Wall location constraints, with room for errors and nudges.
Here `z` is the vertical cosine after the hemisphere adjustment. -/
def Window (p : K) (w : Copy) (a t R z : K) : Prop :=
  a ∈ Icc 0 (1.2*p) ∧ |t| ≤ 1.159 ∧
  |z - a.cos * t.cos| ≤ p^3 ∧ |R - radial p w a t| ≤ p^3

structure Scene (r : ℝ) : Prop where
  hush {z} : crownYK z ≤ 0.55 → roofK r |z| ≤ top z - 0.0001
  defeat {z} : K.real (y1 r) - 3*K.real r ≤ crownYK z →
    top z + 2*K.real r ≤ roofK r |z|
  latitude {z} : 0.55 ≤ crownYK z → 0.52 ≤ |z|
  aisle {w a t R z} : Window (K.real r) w a t R z →
    0.39 ≤ z ∧ 0.4 ≤ crownYK z ∧ R ∈ Icc 0.109 0.221
  landing {w a t R z} : Window (K.real r) w a t R z → 1.13 ≤ |t| →
    crownYK z ≤ 0.45 ∧ R ≤ top z - 0.0001
  meets {w a t R z} : Window (K.real r) w a t R z → |R - top z| ≤ (K.real r)^3 →
    Meets r w a t (crownYK z)

end Aster

class Asterism : Prop where
  small : ∃ u : ℝ, 0 < u ∧ ∀ [Zoom] {p : ℝ}, 0 < p → p ≤ u → Aster.Scene p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
