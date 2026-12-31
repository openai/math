module
public import OAI.MathematicalPhysics.NewtonianGravity.SitesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
public import Mathlib.Tactic.DeriveFintype

/-!
# Straight flights: definitions

Paper I §§B.1–B.4.

* A leg of the flight route, between the base station and a leaf station
  (either way).
* The linear free transfer at fixed duration on sticking data (positions
  and momenta after merging the traveler at the current station).
  We also provide scalar versions (acting on a single scalar row).
* Winding as a duration coordinate. This includes a local inverse function
  `Leg.duration` (with an extra argument `guess` selecting the branch).
* The "good tests": clearance and twist conditions used to choose nearly
  collinear frames in the construction.

Here `p` denotes the number of leaves, NOT a growth exponent (cf. notation
`m` in §B). The masses `m` are indexed by split sites: stationary labels and
one traveler, not the two separate bodies of the binary.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open ContinuousLinearMap
open scoped RealInnerProductSpace

/-! ### Scalar site coordinates -/

namespace SiteRow

variable {κ : Type}

/-- Scalar as one-dimensional. -/
def oneDim : SiteRow κ →L[ℝ] Y κ 1 :=
  pi fun _ => 1

/-- Restrict a functional to one dimension. -/
def scalar (f : Y κ 1 →L[ℝ] V 1) : SiteRow κ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp (f.comp oneDim)

def gap (i : Option κ) : SiteRow κ →L[ℝ] ℝ :=
  scalar (Y.gap i)

variable [Fintype κ] (m : Mass (Option κ))

def mom (i : Option κ) : SiteRow κ →L[ℝ] ℝ :=
  scalar (Y.mom i)

def pos (i : Option κ) : SiteRow κ →L[ℝ] ℝ :=
  scalar ((proj i).comp (Y.pos m))

def vel (i : Option κ) : SiteRow κ →L[ℝ] ℝ :=
  scalar ((proj i).comp (Y.vel m))

def relPos (i : Option κ) (j : κ) : SiteRow κ →L[ℝ] ℝ :=
  gap (Y.other i j) - gap i

def relVel (i : Option κ) (j : κ) : SiteRow κ →L[ℝ] ℝ :=
  vel m (Y.other i j) - vel m i

def kinetic (x : SiteRow κ) : ℝ :=
  Y.kinetic m (oneDim x)

end SiteRow

namespace Y

variable {κ : Type} {d : ℕ}

/-- Collapse the traveler label onto station i. -/
def collapse (i : Option κ) : Option (Option κ) → Option κ :=
  labelCases i (fun j => j)

/-- Straight motion, parametrized by winding (in the model with total
energy e, the energy not accounted for by `kinetic` is that of the binary). -/
def atCount [Fintype κ] (m : Mass (Option κ)) (k e w : ℝ) (z : Y κ d) :
    Y κ d :=
  free m (w * Kepler.period k (e - kinetic m z)) z

end Y

namespace One

abbrev StationIx (p : ℕ) := Option (Fin p)
abbrev SplitIx (p : ℕ) := Option (StationIx p)

/-- Directed leg between base and leaf. -/
@[ext]
structure Leg (p : ℕ) where
  leaf : Fin p
  /-- `true` on return from leaf to base. -/
  back : Bool
  deriving DecidableEq, Fintype

variable {p d : ℕ}

namespace Leg

open Y (station traveler joined)

variable (l : Leg p)

def src : StationIx p :=
  if l.back then some l.leaf else none

def dst : StationIx p :=
  if l.back then none else some l.leaf

def reverse : Leg p :=
  ⟨l.leaf, !l.back⟩

def sign : ℝ :=
  if l.back then -1 else 1

/-- Relative velocity *traveler minus destination station* for the
arrival at `t` (unchanged velocity convention at arrival). -/
def endV (t : ℝ) : Y (Fin p) d →L[ℝ] V d :=
  t⁻¹ • (Y.gap l.dst - Y.gap l.src)

variable (m : Mass (SplitIx p))

/-- Recoil factor: (station + traveler mass) / station mass. -/
def recoil : ℝ :=
  (m (station l.src) + m traveler) / m (station l.src)

/-- Relative velocity *traveler minus source station* required at departure. -/
def splitV (t : ℝ) : Y (Fin p) d →L[ℝ] V d :=
  l.recoil m • (l.endV t + (Y.delta l.dst l.src).comp (Y.vel (joined m l.src)))

def depart (t : ℝ) : Y (Fin p) d →L[ℝ] Y (StationIx p) d :=
  (Y.splitL m l.src).comp
    (ContinuousLinearMap.prod 1 (ContinuousLinearMap.prod 0 (l.splitV m t)))

def arrive (t : ℝ) : Y (Fin p) d →L[ℝ] Y (StationIx p) d :=
  (Y.free m t).comp (l.depart m t)

/-- Transfer from sticking data at departure to sticking data at arrival.
Uses common units. -/
def transfer (t : ℝ) : Y (Fin p) d →L[ℝ] Y (Fin p) d :=
  (Y.join m l.dst).comp (l.arrive m t)

def flightK (t : ℝ) (y : Y (Fin p) d) : ℝ :=
  Y.kinetic m (l.depart m t y)

/-- Winding: real number of Kepler revolutions divided by L.
`k` is the Jacobi-coordinate binary Kepler coefficient; `e` the total energy. -/
def winding (k e t : ℝ) (y : Y (Fin p) d) : ℝ :=
  t / Kepler.period k (e - l.flightK m t y)

/-- Twist. Proportional to `∂ winding / ∂ t` at either fixed endpoint. -/
def twist (e t : ℝ) (y : Y (Fin p) d) : ℝ :=
  l.flightK m t y - e - 3/2 * m traveler * ⟪l.splitV m t y, l.endV t y⟫

structure Regular (e t : ℝ) (y : Y (Fin p) d) : Prop where
  time_pos : 0 < t
  energy : e < l.flightK m t y
  twist_ne : l.twist m e t y ≠ 0

/-- Local duration solve for given winding. Used near a known root. -/
def duration (k guess : ℝ) (y : Y (Fin p) d) (e w : ℝ) : ℝ :=
  Classical.epsilon fun t =>
    l.winding m k e t y = w ∧
    ∀ t', l.winding m k e t' y = w → dist t guess ≤ dist t' guess

/-- Middle-section mismatch of straight half-flight predictions, w total
winding, u winding from departure, in common units. -/
def mismatch (k e w u : ℝ) (y : Y (Fin p) d) (v : V d)
    (y' : Y (Fin p) d) (v' : V d) : Y (StationIx p) d :=
  Y.atCount m k e u (Y.split m l.src y 0 v) -
    Y.atCount m k e (u-w) (Y.split m l.dst y' 0 v')

def endVS (t : ℝ) : SiteRow (Fin p) →L[ℝ] ℝ :=
  SiteRow.scalar (l.endV t)

def splitVS (t : ℝ) : SiteRow (Fin p) →L[ℝ] ℝ :=
  SiteRow.scalar (l.splitV m t)

def departS (t : ℝ) : SiteRow (Fin p) →L[ℝ] SiteRow (StationIx p) :=
  (proj (0 : Fin 1)).comp ((l.depart m t).comp SiteRow.oneDim)

def arriveS (t : ℝ) : SiteRow (Fin p) →L[ℝ] SiteRow (StationIx p) :=
  (proj (0 : Fin 1)).comp ((l.arrive m t).comp SiteRow.oneDim)

/-- Scalar transfer, acting row-wise. -/
def S (t : ℝ) : SiteRow (Fin p) →L[ℝ] SiteRow (Fin p) :=
  (proj (0 : Fin 1)).comp ((l.transfer m t).comp SiteRow.oneDim)

end Leg

/-! ### Regularity and clearance tests -/

/-- Clearance tests at a station visit. `m` the *joined* masses. `R` the
longitudinal row, `T` a divided transverse row (can subtract off a multiple
of `R`). -/
structure VisitTest (m : Mass (StationIx p)) (i : StationIx p)
    (R T : SiteRow (Fin p)) : Prop where
  gap_pos (j) : 0 < R.1 j
  gap_det {j k} : j ≠ k → R.1 j * T.1 k - T.1 j * R.1 k ≠ 0
  mom_ne (j) : R.2 j ≠ 0
  rel_ne (j) : SiteRow.relPos i j R ≠ 0
  rel_dist : Function.Injective (fun j => |SiteRow.relPos i j R|)
  rel_det (j) :
    SiteRow.relPos i j R * SiteRow.relVel m i j T -
      SiteRow.relPos i j T * SiteRow.relVel m i j R ≠ 0

namespace Leg

/-- Not either intended contact (nor equal). -/
def Apart (l : Leg p) (i j : SplitIx p) : Prop :=
  Y.collapse l.src i ≠ Y.collapse l.src j ∧ Y.collapse l.dst i ≠ Y.collapse l.dst j

/-- Split flight clearance. -/
structure Safe (l : Leg p) (m : Mass (SplitIx p))
    (R T : SiteRow (StationIx p)) : Prop where
  velocities : Function.Injective (fun i => SiteRow.vel m i R)
  velocity_ne (i : SplitIx p) : SiteRow.vel m i R ≠ 0
  origin (i : SplitIx p) :
    SiteRow.pos m i R * SiteRow.vel m i T - SiteRow.pos m i T * SiteRow.vel m i R ≠ 0
  det {i j} : l.Apart i j →
    (SiteRow.gap i R - SiteRow.gap j R) * (SiteRow.vel m i T - SiteRow.vel m j T) -
    (SiteRow.gap i T - SiteRow.gap j T) * (SiteRow.vel m i R - SiteRow.vel m j R) ≠ 0

/-- Leg tests on the first two rows at departure. -/
structure GoodTest (l : Leg p) (m : Mass (SplitIx p)) (t : ℝ)
    (R T : SiteRow (Fin p)) : Prop where
  src : VisitTest (Y.joined m l.src) l.src R T
  dst : VisitTest (Y.joined m l.dst) l.dst (l.S m t R) (l.S m t T)
  safe : l.Safe m (l.departS m t R) (l.departS m t T)
  regular : l.Regular m 0 t (SiteRow.oneDim R)

end Leg

/-! ### Change of units -/

/-- Flight length gain, velocity gain. Multiply the departing units by
these factors to get the arriving units. Thus times are divided by
`g.time` when converting durations expressed in departure units to
the same durations expressed in arrival units. -/
abbrev Gain := ℝ × ℝ

namespace Gain

def Pos (g : Gain) : Prop :=
  0 < g.1 ∧ 0 < g.2

def time (g : Gain) : ℝ :=
  g.1 / g.2

/-- Gain in L. -/
def ratio (g : Gain) : ℝ :=
  g.1 * g.2^2

/-- Symplectic multiplier of a step (includes change of units). -/
def multiplier (g : Gain) : ℝ :=
  g.1⁻¹ * g.2⁻¹

end Gain

namespace Leg

/-- Transfer, own flight units at each end (`t` in departure units). -/
def step (l : Leg p) (m : Mass (SplitIx p)) (g : Gain) (t : ℝ) :
    Y (Fin p) d →L[ℝ] Y (Fin p) d :=
  (Y.scale g.1⁻¹ g.2⁻¹).comp (l.transfer m t)

/-- Scalar step. -/
def stepS (l : Leg p) (m : Mass (SplitIx p)) (g : Gain) (t : ℝ) :
    SiteRow (Fin p) →L[ℝ] SiteRow (Fin p) :=
  (SiteRow.scale g.1⁻¹ g.2⁻¹).comp (l.S m t)

end Leg
end One
end OAI.MathematicalPhysics.NewtonianGravity
