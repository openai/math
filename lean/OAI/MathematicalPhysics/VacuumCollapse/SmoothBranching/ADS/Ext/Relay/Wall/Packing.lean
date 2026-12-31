module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Roads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Aster

/-!
# Packing the charts

Location claims for the wall. In particular the charts

* are out in `far`, away from both low-level systems of annuli;
* are each in a single hemisphere;
* land below the ridge of the bridge;
* have a cap-preservation property, with a small loss on
  inclination, when returning to launch.

We state these claims without using acquisition or the sleeves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

open Roads Zinc Silo Set
open Room (Pin)

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Forecast] [Block] [Grain]

section
variable [Zoom]

/-- Position constraints for a chart. -/
structure Site (h : Hall K) (w : Copy) (e : Bool) (z : Param K) (x : K4) : Prop where
  white : white h x
  radius : Hall.radius x ∈ Icc 2.99 3.01
  level : h.d ^ s 603 ≤ h.level x
  far : far h x
  off : h.off x ≤ -1
  hemisphere : 1 ≤ unflip e (x 3)
  window : Aster.Window p w (z.1 1) z.2 (h.R x) (zed x)
  landing : 1.13 ≤ |z.2| →
    lat x ≤ 0.45 ∧ h.R x ≤ ridge x - 0.0001
  cap : u x ≤ 0.8 → 2 ≤ |x 3|

variable [Factory]

/-- Meeting these constraints and having mild speed, and the
inclination property. -/
structure Packed (b : Brochure) : Prop where
  site {w e z} {x : Pin} : z ∈ band p → Place b w e z x →
    Site b.hall w e z x.2
  paths (w : Copy) {z} : z ∈ band p → route w z ⊆ band p
  prefix_cap {w e z} {x : Pin} : z ∈ band p → Place b w e z x →
    u x.2 ≤ 0.8 →
    ∀ y ∈ route w z, y ∈ band p ∧
      u (Factory.studio.place b w e x.1 y) ≤ u x.2 + 0.001
  speed {w e z} {x : Pin} : z ∈ Course.sheet p → Place b w e z x →
    Cart.size (vec b w e x.1 z (0,1)) ≤ 10 ∧
    |dR b.hall x.2 (vec b w e x.1 z (0,1))| ≤ 1

end

/-- Packing claims. -/
class Pack [Factory] [Aperture] [Vista] [Bell] [Rider] : Prop where
  packed [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Packed s.b

/-- Smallness also allows quantitative slot arithmetic to pick up
the constant scale `p`. We include here explicit bounds so it can
behave well with tactic parameters (allowing a very generous budget
of bits; we don't attempt a sharp upper bound on `p`). -/
class Starlight : Prop where
  scene [Zoom] : Aster.Scene Grain.p
  tiny : Grain.p ≤ 1e-100
  small [Zoom] : (2 : K) ^ Nat.pow 2 256 ≤ p.sqrt⁻¹
  low [Zoom] : (10 : K) ^ 400 ≤ p.sqrt⁻¹

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
