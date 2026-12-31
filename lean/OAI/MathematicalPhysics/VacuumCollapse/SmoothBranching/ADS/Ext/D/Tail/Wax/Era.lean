module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Glaze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCoat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenRepair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths

/-!
# Waxing through the wake

In the exterior compact iteration, an important annual operation
is extending accuracy all the way into a deep annulus. This comes
up both in initialization and at the turn of a generation.

The operation works at one year, keeping the waves, programs etc.
already set up there, but closing out the effective solve on their
background. In particular we'll need to be incorporating the right
effects in advance for the *next* generation.

For this we'll make a localized change of the soft metric and of
optical comparison data. The wage fields here are to account for
that change; in particular to keep sharp regularity and symmetries
in the chamber and to have the resulting high accuracy available
for neighboring renewal work.

* `Era`: setup (data).
* `Tender`: work done approaching the operation.
* `Skin`: bedding options in the operation.
* `Earns`: results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo
open scoped Matrix
variable [Request] [Design] [Forecast] [Zoom]

/-- Active year, at the point of extending into a deep wake. -/
structure Era where
  pb : Bool
  print : Hy Relay.Print
  hall : Hall K
  y : Slip
  z : Slip
  ledger : K → Relay.Ledger K
  ga : Cloth K
  venue : Cloth K
  fake : K
  /-- Level reached. -/
  u : K
  g : K → Cloth K
  plate : Plate.Suite K
  coat : K → Silo.Coat K KC

abbrev Vach := K → Prize K KC
abbrev Reach := K → ℤ → (Fin 4 → K) → K

namespace Era
variable (e : Era)

abbrev ann := e.hall.ann
abbrev mz := e.hall.mz
abbrev level := e.hall.level
abbrev lam := e.hall.lam
abbrev a := e.y.dial.a
abbrev W := Hall.collar e.y.X
abbrev DL := e.y.dial.Ldiam
abbrev Aperture := e.y.dial.Admit e.ann
abbrev nom : K → Cloth K := fun v => (e.ledger v).nom
abbrev repair := repairK e.ann e.venue

def win (l h : K) : Set (Fin 4 → K) :=
  {x | l ≤ e.level x ∧ e.level x ≤ h}

/-! ## Rates -/

def wd : ℝ :=
  if e.pb then e.y.x * c 89 else e.y.x * c 75

def plateIn : ℝ :=
  if e.pb then e.y.x * c 90 else e.y.x * c 79

def plateOut : ℝ :=
  if e.pb then e.y.x * c 94 else e.y.x * c 79

def bridge : ℝ :=
  if e.pb then e.z.x * e.z.page.v 225 else e.y.x * e.y.page.v 225

abbrev β := (e.y.oldPage.v 230.65 : ℝ)⁻¹
abbrev w := (e.y.oldPage.v 230.75 : ℝ)⁻¹

def mv : ℝ :=
  if e.pb then e.y.x * c 80 else e.y.x * c 74

def tz (d : ℝ) : ℝ :=
  if e.pb then max (0.669*d) (0.52*d + 0.795*e.y.x) else 0.669*d

def rx (d : ℝ) : ℝ :=
  if e.pb then max (1.08*d) (d + 0.795*e.y.x) else 1.08*d

def ry (d : ℝ) : ℝ :=
  max (0.675*d)
    (if e.pb then 0.53*d + 0.795*e.y.x else e.y.x * (e.β + 0.023*e.w))

/-- Additional local regularity: full axial symmetry,
sharp widths in the pocket with spectator. -/
structure Warm (zone : Set (Fin 4 → K)) (f : K → Cloth K) : Prop where
  axial (v x) : x ∈ zone → ∀ z, f v (AxK.rot z x) = AxK.rotM z * f v x * (AxK.rotM z)ᵀ
  wx (v p) : p ∈ e.ann.pocketBand → e.ann.pocketChart p ∈ zone → ∀ d, ExactPrice d (p 2) →
    Hol (fun z : K × (Fin 4 → K) => f z.1 (e.ann.pocketChart z.2))
      (disc e.mv v ×ˢ box ![e.tz d, e.tz d, e.rx d, e.ry d] p)

def ceiling : K :=
  if e.pb then 3 * e.DL else 3 * e.u

/-! ## Ingress

`plain` will be a readout of the effective equations with
one contribution left out (a faster guest).
-/

structure Tender (plain : Vach) (reach : Reach) : Prop where
  gross : Warden.Gross e.wd e.hall e.y.time e.venue e.fake e.g
  price (v x) : Price e.bridge (e.g v x - e.nom v x)
  top (v x) : x ∈ e.win e.u (3*e.u) →
    Price (e.y.f * e.y.page.v 233.85) (e.g v x - e.ga x)
  warm : e.pb = true → e.Warm (e.win e.u (3*e.DL)) e.g
  works : Plate.Works e.plateIn e.plate
  periods : Plate.Periods e.hall e.y fun v => (e.plate v).H
  near (v) : Plate.OnNear e.hall (3*e.u) (e.plate v).S
  axial (v z) : z ∈ Plate.slit → |e.level z.1| ≤ 3*e.u → Plate.AxialAt (e.plate v).H z
  upper (v) (j : Year.Rank) (x) : e.u ≤ e.level x → e.hall.Scan e.y.X (-0.02) x →
    reach v ((j.val : ℤ) - 1) x ≤ 0.977 →
    (plain v).Fits e.hall (e.hall.coneWidth e.y.X (-0.02)) (54.8 * e.y.year.p j) (e.plate v) x
  inlet (v x) : x ∈ e.win e.u (3*e.u) →
    (plain v).Fits e.hall (e.hall.coneWidth e.y.X (-0.02)) (55.1 * e.y.year.p 0) (e.plate v) x
  gold (v x) : x ∈ e.win e.u (3*e.u) → ¬ e.Aperture 240 x →
    (plain v).Fits e.hall (e.hall.coneWidth e.y.X (-0.02)) (8.3 * e.y.year.P 31) (e.plate v) x

/-! ## End state -/

structure Skin (h : K → Cloth K) : Prop where
  gross : Warden.Gross e.wd e.hall e.y.time e.venue e.fake h
  price (v x) : Price e.bridge (h v x - e.nom v x)
  patch (v x) : e.level x ≤ 0.03e-6 * e.W → h v x = e.repair x
  thru (v x) : 1.9 * e.u ≤ e.level x → h v x = e.g v x
  clean (v x) : e.level x ≤ 10^6 * e.a →
    Price (e.y.f * e.y.page.v 228) (h v x - e.repair x)
  top (v x) : x ∈ e.win (0.07e-6 * e.W) (3*e.u) →
    Price (e.y.f * e.y.page.v 233.52) (h v x - e.ga x)
  warm : e.Warm (e.win (0.04e-6 * e.W) e.ceiling) h
  healthy (v x) : Healthy (h v x)
  high (v x) : x ∈ e.win (-0.5*e.u) (2.9*e.u) →
    Price (e.y.f * e.y.page.v 227) (h v x - e.nom v x)

structure Earns (h : K → Cloth K) (P : Plate.Suite K) (prize : Vach) (reach : Reach) : Prop
    extends Skin e h where
  works : Plate.Works e.plateOut P
  periods : Plate.Periods e.hall e.y fun v => (P v).H
  mix (v) : (P v).S = (e.plate v).S
  thru_plate (v z) : z.1 ∉ e.win (0.11e-6 * e.W) (2.4*e.u) → (P v).H z = (e.plate v).H z
  axial (v z) : z ∈ Plate.slit → |e.level z.1| ≤ 3*e.u → Plate.AxialAt (P v).H z
  earns (v) : Bowl.Tuck e.y e.hall (reach v) (prize v) (P v)
  fresh (v x) : x ∈ e.win (0.14e-6 * e.W) (300*e.a) → ¬ e.Aperture 220 x →
    (∀ i j, Price (6 * e.y.year.P 31) ((prize v).E x i j)) ∧
      ∀ ξ, ξ ⬝ᵥ ξ = 1 →
        Price (6 * e.y.year.P 31) ((P v).target (x, ξ) - (prize v).graph (x, ξ))

/-! ## Calibration -/

def basefee := e.y.x / (e.y.page.v 245 : ℝ)^90

def nomwidth := if e.pb then e.basefee else e.y.old * c 98

structure Calibrated : Prop where
  ycut : e.y.Cut
  zcut : e.z.Cut
  step : e.y.SendsTo e.z
  ytime : e.y.Timing e.hall.lane
  ztime : e.z.Timing e.hall.lane
  pb : e.pb = true ↔ e.y.age = 0
  u_pos : 0 < e.u
  init : e.pb = true → e.u = 10^7 * e.a
  exit : e.pb = false → ExactPrice (e.y.x * (e.β + 0.05*e.w)) e.u
  regular : e.ann.Regular e.basefee
  lam : Price 0 e.lam
  mz_pos : 0 < e.mz
  integer : IntK e.mz

structure Anchor : Prop extends Calibrated e where
  gross : Warden.Gross e.nomwidth e.hall e.y.time e.venue e.fake e.nom
  healthy (v x) : Healthy (e.nom v x)
  quiet (v x) : |e.level x| ≤ 10*e.DL → e.nom v x = e.ann.gCart x

end Era

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax
