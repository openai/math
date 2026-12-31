module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSkyCart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy

/-!
# High-inclination optical invariant at a checkpoint

This version is just what's needed for extraction of the late-time
high graph. Taking the footprint of the base map on the reference side
of the plate. As for `Legacy`, use target polar coordinates and a
canonical map, in place of one large mixed generator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc G Harbor

variable [Zoom]

/-- Map on polar phase space. -/
def lensPoint (b : Lens K) (z : TS K) : TS K :=
  (z.1, b.x z, b.mom z)

/-- Energy defect (as in `Harbor.Lens.defect`, here for a reference graph). -/
def lensError (p : Plate K) (b : Lens K) (z : TS K) : K :=
  p.H (lensPoint b z).cart - b.sigma z - b.ham z

variable [Request] [Design] [Block]

def memorialBand (a : Port) : Set (TS K) :=
  {z | z.I ∈ Set.Icc 0.8 1.2 ∧ |z.2.1 2| ≤ 1.51 ∧ 0.095 ≤ z.c ∧
    |z.2.1 1 - 3| + |z.2.2 1| ≤ a.pow (s 740)}

structure Memorial (a : Port) (p : Plate K) (e : ℝ) (b : Lens K) : Prop where
  lifts : LiftsOn b.base (memorialBand a)
  hol : ∃ r, ∀ z ∈ memorialBand a, Hol b.base (disc r z)
  freq_hol : ∀ z ∈ memorialBand a, HolAt b.freq (z.1, z.c)
  contact : ∀ z ∈ memorialBand a, b.Contact z
  close : ∀ z ∈ memorialBand a, Cart.size (lensPoint b z - z) ≤ a.pow (s 255)
  close_dif : ∀ z ∈ memorialBand a, ∀ v, Cart.size v ≤ 1 →
    Cart.size (difZ (lensPoint b) z v - v) ≤ a.pow (s 255)
  radial : ∀ z ∈ memorialBand a, z.foot = z →
    |b.x z 1 - 3 - a.s * z.c| + |b.mom z 1| ≤ a.s * a.pow (s 254)
  jet : ∀ z ∈ memorialBand a, z.foot = z →
    ∀ v, Cart.size v ≤ 1 → Price e (difZ (lensError p b) z v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
