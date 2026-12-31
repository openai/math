module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TFillTable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Final
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomStationLow

/-!
# Stock for filling the annuli

The output we require of the stationary preparation (ADS `tglide`,
especially the freeze, bridge and sealing).

* `bed`, `gate` for building the finalization metrics.
* The *central* solution works across the main quiet sleeve.
* At a satellite one will need a new `Reservoir` using the actual
  cosmological constant and incorporating **all** renewals. For now
  we have a very precise forecast there, using the main venue.
* Each `gate` turns on near a private glider. On satellites it
  also signals via `off` where we only need the main iteration on
  part of the shell.
* We also need some of these guarantees in late years; see `Reused`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Glide
open Room.Station (Backdrop)
open scoped ContDiff Matrix.Norms.Elementwise

variable [Request] [Design] [Forecast] [Block]

/-- Gate near a private annulus (zero at the central pitch);
fixed soft bed in computational coordinates there. -/
class Flask [Request] [Design] [Forecast] [Block] where
  gate : DiskID → Hy (V 4 → ℝ)
  soft : DiskID → Hy (Cloth ℝ)

export Flask (gate)

/-- Soft metric. On main we can just use the central solution
(globally extended). -/
def bed [Table] [Flask] : Lane → Hy (Cloth ℝ)
 | .main => Table.q
 | .disk i => Flask.soft i

/-- Wages for the stock, before further losses. -/
def seed : Lane → ℝ
 | .main => s 579.75
 | .disk _ => s 474

structure Vac (Λ : ℝ) (g : Cloth ℝ) (x : V 4) : Prop where
  metric : EE.Spot.IsMetricAt g x
  ricci : EE.Spot.ricci g x = Λ • g x

/-- Quiet field made available through a private sleeve. It must
work there as genuine stationary solution and have width guarantees
even in late years. To that end we identify a raw elliptic
response, with both its sources vanishing through the sleeve. -/
def Reservoir [Flask] [Ell.Respond] [Ell.Threshold] [UIdx]
    (i : DiskID) (g : Cloth ℝ) : Prop :=
  ∃ S H, Ell.Safe h holeSpin (-3 * m ^ 2) S H ∧ Ell.Fine h ∧
    ∀ x, |gate i x| < 0.01 →
      g x = Ell.cr h holeSpin (-3 * m ^ 2) S H x ∧ S x = 0 ∧ H x = 0 ∧
      Vac (-3 * m ^ 2) g x

/-- Reread at other worlds. -/
def atWorld (u : Hy UIdx) {α : Type} (f : Hy α) : Hy α := fun [i : UIdx] => @f (@u i)

abbrev dawn : Hy UIdx := fun [u : UIdx] => u

def order [Zoom] (u : Hy UIdx) (l : Lane) : K :=
  if l = .main then 1 else K.of (atWorld u T.mz)

variable [Table] [Flask] [Vista]

abbrev readCloth [Zoom] (g : Hy (Cloth ℝ)) : Cloth K :=
  shadowZ (KV 4) (KMat 4 4) g

structure Clean [UIdx] : Prop where
  screw (i) : 0 < (Table.screw i).a
  bed (l) : ContDiff ℝ ∞ (bed l) ∧ Ell.SymM (bed l)
  gate (i) : PlainPitch (gate i)
  smooth (i) : ContDiff ℝ ∞ (Flask.gate i)
  support (i) (x) : -0.2 ≤ Flask.gate i x → |Ax.srad x - 3| ≤ 0.1
  off : PlainPitch Vista.off
  satellite (x) :
    (∀ i, i ≠ 1 → Flask.gate i x - 0.02 ≤ Vista.off x) ∧
      ∃ i, i ≠ 1 ∧ Vista.off x = Flask.gate i x - 0.02

structure Clear [Zoom] (u : Hy UIdx) (w : ℝ) : Prop where
  clean : Ev (atWorld u Clean)
  bed (l) : RateZ (atWorld u (bed l)) (Set.univ : Set (KV 4)) 0 (w * seed l)
  gate (i) : RateZ (atWorld u (gate i)) (Set.univ : Set (KV 4)) 0 (w * s 476)
  off : RateZ (atWorld u Vista.off) (Set.univ : Set (KV 4)) 0 (w * s 476)
  venue (l) :
    Firm (w * seed l) l (order u l)
      (readCloth (atWorld u (Vista.venue l))) (atWorld u (Vista.venue l))
  screw (i) :
    Reads (Screw.read (atWorld u (Table.screw i))) (atWorld u (Table.screw i))
  mild (i) : (Screw.read (atWorld u (Table.screw i))).Mild

class Reused [Script] : Prop where
  holds [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Desk.Late → Clear Scenario.world 0

/-! ## Forecast at the block zoom -/

def gateK (i : DiskID) : KV 4 → K := shadowZ (KV 4) K (gate i)

/-- The forecast for a quiet sleeve (in its computational coordinates). -/
def mood : Lane → Cloth K
 | .main => readCloth Table.q
 | .disk i =>
    (Screw.read (Table.screw i)).pull
      (if i = 1 then readCloth Table.q else readCloth (Vista.venue .main))

variable [Ridge] [Loop] [Fleet]

/-- Pitch displacement in units of the final quiet half-width.
Uses the *naked* pitch function. -/
def tick (l : Lane) (x : KV 4) : K :=
  let b := (Fleet.naked l).ann
  (b.pitch x - b.p₀) / quiet .base l

def NearCost (l : Lane) (g : Cloth K) (x : KV 4) : Prop :=
  Price (charge l 1.722) (g x - (Fleet.naked l).ann.gCart x)

/-- Includes margins for using the forecast at slightly different
pitches and for sealing on overlaps. -/
class Full [Backdrop] [Ell.Respond] [Ell.Threshold] : Prop where
  holds : Clear dawn 1
  venue (l) (x) : x ∈ (Belt.base l).area → NearCost l (readCloth (Vista.venue l)) x
  soft (l) (x) : x ∈ (Belt.base l).area → NearCost l (readCloth (bed l)) x
  sleeve (l) (x) : |tick l x| ≤ 20 → NearCost l (mood l) x
  sensor (i) (x) (y) (hy : |y| ≤ 0.2) :
    (gateK i x ≤ y ↔ tick (.disk i) x ≤ y * 1000) ∧
    (y ≤ gateK i x ↔ y * 1000 ≤ tick (.disk i) x)
  core : Ev (Reservoir 1 Table.q)
  region {x} {xr : Hy (V 4)} :
    Reads x xr → |AxK.srad x - 3| ≤ 0.4 →
    tick .main x ≤ 10 → tick (.disk 1) x ≤ 10 →
    Ev (Vac (-3 * m ^ 2) Table.q xr)
  gauge (i) : i ≠ 1 → Ev (∀ x, |gate i x| < 0.01 → Backdrop.H x = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
