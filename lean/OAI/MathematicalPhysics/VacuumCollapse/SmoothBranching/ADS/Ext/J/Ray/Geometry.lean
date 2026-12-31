module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour

/-!
# Geometric costs and elementary pilot-ray optics
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open T.Glide
open scoped Matrix

section
variable [Zoom]

/-- Null covector on the pilot Hamiltonian graph. -/
def down (b : Spine K) (z : Point) : X4 := ktx (-pil b z) z.2

/-- Its contravariant velocity. -/
def wind (b : Spine K) (z : Point) : X4 := (b.g z.1)⁻¹ *ᵥ down b z

/-- Right hand side of geodesic equation for spatial momenta, using velocity. -/
def force (b : Spine K) (q v : X4) : KV 3 :=
  fun i => pair (difZ b.g q (Pi.single i.succ 1)) v v / 2
end

namespace Tour

section

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

abbrev cost1 := 1000 * s.geo
abbrev cost2 := 1000 * s.cost1
abbrev cost3 := 1000 * s.cost2

def Near (q : X4) : Prop := ∃ i, High s.cost1 (q 2 - s.p i)

/-- Local Laws at a nonzero momentum. -/
structure Optical (z : Point) : Prop where
  mul : s.b.g z.1 *ᵥ wind s.b z = down s.b z
  null : down s.b z ⬝ᵥ wind s.b z = 0
  pos : 0 < wind s.b z 0
  unique (p : X4) : ksp p = z.2 →
    p ⬝ᵥ ((s.b.g z.1)⁻¹ *ᵥ p) = 0 →
    0 < ((s.b.g z.1)⁻¹ *ᵥ p) 0 → p = down s.b z
  conic (a : K) : 0 < a → pil s.b (z.1,a • z.2) = a * pil s.b z
  wind_conic (a : K) : 0 < a → wind s.b (z.1,a • z.2) = a • wind s.b z
  periodic (v : X4) : v 2 = 0 → Turn (v 3) →
    pil s.b (z.1+v,z.2) = pil s.b z
  char :
    (wind s.b z 0) • Plate.charVec (pil s.b) z =
      (wind s.b z, force s.b z.1 (wind s.b z))
  holAt : HolAt (pil s.b) z
  hol : Low s.cost2 z.2 → Hol (pil s.b) (disc s.cost3 z)
  wind_hol : Low s.cost2 z.2 → Hol (wind s.b) (disc s.cost3 z)
  price {r} : Price r z.2 → Price (r - s.cost1) (pil s.b z)
  wind_price {r} : Price r z.2 → Price (r - s.cost1) (wind s.b z)
  wind_low {r} : Low r z.2 → Low (r + s.cost1) (wind s.b z 0)

/-- Location-only data and normalized glider. -/
structure Heading (q : X4) : Prop where
  band : q ∈ s.b.band
  hol : Hol (gl s.b) (disc s.cost1 q)
  axial : gl s.b q 0 = 1
  price : Price (-s.cost1) (gl s.b q)
  periodic (v : X4) : v 2 = 0 → Turn (v 3) → gl s.b (q+v) = gl s.b q
  wind_eq : wind s.b (q, gl s.b q) = s.b.cu (q 2) • s.b.vel q
  geo : difZ (gl s.b) q (wind s.b (q, gl s.b q)) =
    force s.b q (wind s.b (q, gl s.b q))
  force_zero (v) : force s.b q v 0 = 0
  nonsing : (s.b.g q).det ≠ 0
  symm : (s.b.g q).IsSymm

structure Geometry : Prop where
  optical {z : Point} : s.Near z.1 → z.2 ≠ 0 → s.Optical z
  heading {q} : s.Near q → s.Heading q
  lifts_pil : LiftsOn (pil s.b) {z | s.Near z.1 ∧ z.2 ≠ 0}
  lifts_wind : LiftsOn (wind s.b) {z | s.Near z.1 ∧ z.2 ≠ 0}
  lifts_gl : LiftsOn (gl s.b) {q | s.Near q}

end

end Tour

class GeometryTheory : Prop where
  local_optics [Zoom] [Request] [Design] [Forecast]
    (s : Tour) : s.Ready → s.Geometry

theorem Tour.Ready.geometry [Zoom] [Request] [Design] [Forecast] [GeometryTheory]
    {s : Tour} (h : s.Ready) : s.Geometry :=
  GeometryTheory.local_optics s h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
