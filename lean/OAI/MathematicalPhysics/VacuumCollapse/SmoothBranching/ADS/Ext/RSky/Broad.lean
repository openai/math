module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSkyCart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# High-inclination field inputs

Energy graph comparisons asked of renewals; in particular the
stationary broad field (PB). Also basic assumptions for working with
the high band of the reference graph.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set Filter

section Geometry

variable [Zoom]

/-- Physical high tests (more than enough for the normalizations).
Over a radial range ending at rescaled radius `r`. -/
def Tier (h : Hall K) (r : K) (z : Plate.Pt K) : Prop :=
  z ∈ Plate.band ∧ h.Cone h.aperture z.1 z.2 ∧
  0.091 ≤ h.R z.1 ∧ h.R z.1 ≤ r

/-- Away from the axis. -/
def Away (z : Plate.Pt K) : Prop :=
  0.07 * Hall.radius z.1 ≤ AxK.cylrad z.1

end Geometry

variable [Request] [Design] [Forecast]

/-- The mixed and incoming reference energies agree to high price. -/
def Gain [Zoom] (h : Hall K) (y : Slip) (H H₀ : Plate.Family K) : Prop :=
  ∀ v z, Tier h 1.3 z →
    Price (0.3 * (y.f * y.page.v 234.8)) (H v z - H₀ v z)

variable [Block]

/-- First-year stationary comparison field.
We use the price comparison to `early` for the initial broad (stationary)
solve. `H` is the energy including both near and far renewals. -/
structure Broad [Harbor.Morn] (h : Hall K) (y : Slip) (H : Plate.Family K) : Prop where
  toll : y.x * c 136 ≤ Harbor.Morn.toll
  axial : ∀ v z, Tier h 0.11 z → Plate.AxialAt (H v) z
  station : ∃ g, Plate.Regular (y.x * c 99.95) g ∧
    (∀ z ∈ Plate.band, Plate.AxialAt g z ∧ ∀ t, g (Plate.shift t z) = g z) ∧
    ∀ v z, Tier h 0.243 z → Away z →
      Price (0.3 * (y.f * y.page.v 234.8)) (H v z - g z) ∧
      Price (y.x * c 135) (g z - OpticK.root (Harbor.Morn.early z.1) z.2)

namespace Wave

variable [Zoom] (a : Wave)

/-- Working in a compatible arena with enough aperture. -/
structure Frame (h : Hall K) : Prop where
  s : h.s = a.p.s
  eta : a.d 254 ≤ h.aperture

/-- Width and period conditions for the world field. -/
structure Backing (H : Plate.Family K) : Prop where
  joint : Plate.Joint (a.w 0) H
  round : ∀ v t, Round a.y.time.inherited a.y.time.slow v t → Plate.Holds H v t

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
