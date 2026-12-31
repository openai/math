module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.NominalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Stable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroCoupler
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Field estimates through each chamber

The host and actual fields used for macroscopic propagation,
in each region. In particular the exterior chamber estimates hold
through taper and turnoff of the ribbon fields. The `aux` field for the
annulus is the channel-free local field (even before the inlet,
though there it need not be correct for interior work).

Proof of availability: `Climate` file.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Cyl ER

/-- Chamber where the geometry is well-behaved
(even if the equation does not hold). -/
def Region.chamber [Epoch] [Cur] : Region → Set (X 4)
  | .interior => Ep.work 60
  | .annulus => {x ∈ tube 1 | 0.5 ≤ Ep.startX .inner x}
  | .exterior => tube 1

namespace Ep.Fill

open Set Fourth

variable [Epoch]

/-- Damping robust to small changes in field, settings, and tension. -/
structure Resilient [Cur] (R : Region) (ε : ℝ) (j : TenF) (x : X 4) : Prop where
  damped : R.frozen.Damped j R.norms x
  robust (g : Ten ℝ) (a : Aux ℝ) (c : X 4) :
    dist g (j x) ≤ ε → dist a (R.aux x) ≤ ε → dist c (R.frozen.C j x) ≤ ε →
      Strict g a c (R.norms x) (grad4 R.norms x)

/-- Uniformly smooth fixtures on the torus; bounded inverse tensors
(positivity of the norms obtained separately in the chamber),
weight matching geometry and rate. -/
structure Fixtures (R : Region) : Prop where
  aux : Stable R.aux
  norms : Stable R.norms
  rho : Stable R.rho
  drho : Ev (∀ x ∈ tube 1, ∀ i,
    pd i R.rho x = R.rho x * (Raw.z (R.aux x) i + if i = 0 then Shape.red.rate R else 0))
  z : Ev (∀ x ∈ tube 1,
    Raw.z (R.aux x) = grad4 (ell R.rulingSide) x)
  weight : Ev (∀ x ∈ tube 1,
    R.rho x = Real.exp (ell R.rulingSide x + Shape.red.rate R * x 0))
  rho_pos : ∃ δ : ℝ, 0 < δ ∧ Ev (∀ x, δ ≤ R.rho x)
  inv : ∃ C : ℝ, Ev (∀ x ∈ tube 1,
    ‖invTen (R.norms x).1‖ ≤ C ∧ ‖invTen (R.norms x).2‖ ≤ C)

/-- Low bounds order for the host. -/
def temperOrder := Epoch.num 26_500_000

/-- In each region, smoothness and periodicity, low bounds for host,
comparison to station (for actual, in value and tension in the chamber),
robust damping through the chamber. -/
structure Temper (R : Region) : Prop extends Fixtures R where
  host : Smooth R.host
  actual : Smooth R.actual
  low (x : ℋ (X 4)) : ordinary.Sym temperOrder R.host x 1 1
  match_host : (View.of H (tube 1)).Low temperOrder (-0.03)
    (R.host - station.g R.rulingSide)
  match_actual : (View.of H R.chamber).Bd (-0.03)
    (R.actual - station.g R.rulingSide)
  tension : (View.of H R.chamber).Bd (-0.03)
    (R.frozen.C R.actual - (station.law R.rulingSide).C (station.g R.rulingSide))
  resilient : ∃ ε : ℝ, 0 < ε ∧ Ev (∀ x ∈ R.chamber,
    Resilient R ε R.host x ∧ Resilient R ε R.actual x)

/-- Climate interface: properties in each region, with also
identifications, global (high-order) bands for X and overlap estimates. -/
structure Climate : Prop where
  temper (R) : Temper R
  aux_i : Ev (EqOn Region.interior.aux ((station.law .inner).freeze gStar).a (tube 1))
  aux_x (s : Side) : Ev (EqOn s.region.aux (station.par s).base.a (tube 1))
  norms : Ev (Region.annulus.norms = Region.interior.norms)
  host_i : Ev (EqOn Region.interior.host (gHostNiceOn tuned) (tube 1))
  host_x (s : Side) : (View.all H (X 4)).Band temperOrder hostX 0 s.region.host
  actual_x (s : Side) : (View.all H (X 4)).Band 0 5 0 (gX s)
  overlap (s : Side) : (View.of H over).Null (gX s - pullTen (cross s) (gX s.other))
  aperture : Cv macroX 0 ∧ H.Mag 0 macroX ∧ Ev (0 < macroX)

end Ep.Fill

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
