module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIYard

/-!
# Transition waves: narrow poses

Pose sets describe the weather testing demanded of a raw profile. Here:
the criterion on pose sets (`Yard.Day`). See ADS `dann`, F.C2.
In use, actual poses are based on anisotropic packet geometry.
This criterion instead asks just for properties such as:
over a color footprint, a pose lifts to its chart,
with specific estimates or analyticity for an inventory of geometric
fields. We want e.g. small variation of the contractions of W with
the P and Q matrices so even after multiplying them by a chirp the
variation remains affordable.
Crucially we also ask for the estimates on reaching toward the hinge
endpoints. This is for the TT transports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

variable [Zoom] {ρ : Type}

/-- Affine segment to an edge. -/
def reach (edge u : K) (a : Coord K) : Coord K :=
  (a.1, a.2 + u * (edge - a.2))

variable (y : Yard m ρ)

/-- Required valuation widths on launch motions through a pose. -/
def stamp (h : Hue m) : Fin 3 → ℝ :=
  let time := y.skin.f * (0.8 * (Spice.sig m * m.v 237))
  let ang := db m + 0.8 / m.v 241.1
  ![time, time, y.skin.f * (h.band.scale + ang)]

abbrev toll (h : Hue m) : ℝ := y.skin.f * h.band.chirp
abbrev route : ℝ := y.skin.f * (db m * 2.1)

section

variable (h : Hue m)

abbrev W (a : Coord K) := (y.b.wing h).w 0 a

/-- Path in the chart, over a pose. -/
structure Flight (z : K → (ρ → K) × K4) (a : K → Coord K) : Prop where
  pose : z ∈ y.poses
  patch : ∀ t ∈ delta, (z t).2 ∈ y.patch h
  witness : ∀ t ∈ delta, y.Witness h (z t).2 (a t)
  center : ∀ t ∈ delta,
    (y.b.spindle h).center (a t).1 = (y.b.spindle h).center (a 0).1
  stamp : ∀ t ∈ delta, (a t).1 ∈ box (y.stamp h) (a 0).1
  dw : ∀ t ∈ delta,
    let v := y.W h (a t) - y.W h (a 0)
    Price 0 v ∧
    Price (y.toll h) (contract v (y.b.P h)) ∧
    Price (y.toll h) (contract v (y.b.Q h))
  arc : Arc a
  w : Arc (fun t => y.W h (a t))
  shine : Arc (fun t => (y.b.wing h).shine (a t).1)
  canvas : Arc (fun t => (y.b.wing h).canvas (a t))
  pol : Arc (fun t => (y.b.wing h).pol 0 (a t))
  ijac : Arc (fun t => (y.b.jac h (a t))⁻¹)
  hinge : Arc (fun t => (y.b.wing h).hinge (a t))
  tick : Arc (fun t => (y.b.wing h).tick (a t).1 (a t).2)

/-- With the property also after displacements toward the hinge. -/
structure Mile (z : K → (ρ → K) × K4) (a : K → Coord K)
    : Prop extends y.Flight h z a where
  taxi (e u : K) : (e = -y.skin.edge h ∨ e = y.skin.edge h) → u ∈ Set.Icc 0 1 →
    let q t := reach e u (a t)
    y.Flight h (fun t => ((z t).1, (y.b.chart h).pos (q t))) q

end

/-- Geometric obligations on a set of poses. -/
structure Day [Finite ρ] : Prop where
  arc {z} : z ∈ y.poses → Arc z
  route (h σ x) : Arc x → x 0 ∈ y.patch h →
    Set.MapsTo x delta (disc y.route (x 0)) →
      (fun t => (σ, x t)) ∈ y.poses
  shift {z d} : z ∈ y.poses → High y.skin.f d →
    (fun t => ((z t).1, (z t).2 + d)) ∈ y.poses
  kin {h z t} : z ∈ y.poses → t ∈ delta → (z t).2 ∈ y.patch h →
    ∃ a, y.Mile h z a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard
