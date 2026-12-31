module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Stamp.Timing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Edition


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField MovingDomain ApertureScript Orr StressInverse Cadence PortEnvironment
open ClockAgreement Set
open BufferedCylinder (Day Hall)
open Material (Farm)
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale] [Params]

namespace Stamp

/-- Spatial station evidence: pose and its shifts in all land
directions. In particular for the short station when such caps
are not being paid on the long one. -/
structure Visit {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (D : Set 𝓡) (S : MovingDomain.Sheet X) (R Y : 𝓡 → ℝ) (fee contrast : ℝ)
    (P : X → Path) : Prop where
  runs : ∀ x ∈ S.dom, Runs D (P x)
  price : ∀ x ∈ S.dom, ∀ t ∈ D,
    Point (R t) (Y t) fee (P x t)
  ni : NearlyInternalOn (fun p => P p.2 p.1) (D ×ˢ S.dom)
  filed : ∀ t ∈ D, MovingDomain.HasLineExtensionBound S (fun x => P x t)
  shift : ∀ x ∈ S.dom, ∀ y ∈ S.dom, y - x ∈ S.dir x → ∀ t ∈ D,
    Bill (R t) (Y t) contrast contrast ((P y t).1 - (P x t).1)

/-! ## Q dwell -/

variable [Material.Farm] [Badge] [BufferedCylinder.Day] [Act]
  [LaunchLabels.Address] [FinalInsertion.Collars] [FinalInsertion.InsertionBounds]
open FinalInsertion.InsertionBounds

def wedge (s : Seat) (t : 𝓡) := ‖(s.frame t).D * (s.frame t).q‖

def distance (s : Seat) (L p t : 𝓡) :=
  max ‖s.peak L t - p‖ ‖(s.shape t).r‖

/-- Q-dwell stability (long station). -/
class Damped : Prop where
  same : ∀ i, ∀ x ∈ landQ i,
    ∀ t ∈ base.U, t ≤ Era.rise → ∀ u ∈ base.U, u ≤ Era.rise →
    ‖u - t‖ ≤ Era.low →
    wedge (seatQ i x) u = wedge (seatQ i x) t ∧
    ∀ b ∈ irange 0 (topQ i), ∀ p,
      let L := rateQ i b x
      ‖p - highQ i b x‖ ≤ ‖widthQ L‖ →
      distance (seatQ i x) L p u = distance (seatQ i x) L p t

end Stamp

/-!
## Geometry for the bias

The stamp for the mesh takes care of exactness. We pay wide costs for
the seat geometry and the normalized width and offset of the peak,
for the cider formula. Through older temporal apertures; in Q also
through the older spatial apertures after airing the P yaws.
-/

section Wide

open NonlinearStack

/-- Through a ray, taking normalized coordinates as for
`Vintage.cider`. -/
structure Thirst (c r : 𝓡 → 𝓡) (P : ℝ) : Prop where
  gap : P⁻¹ ≤ ‖r 0‖
  fee : ∃ δ < 1,
    Fare (fun t => r t - r 0) (δ * ‖r 0‖) ∧
    Fare (fun t => c t - c 0) (δ * max 1 (max ‖c 0‖ ‖r 0‖))

def through (t : 𝓡 → 𝓡) (s : 𝓡 → Seat) (L center width : 𝓡 → 𝓡) :=
  Thirst
    (fun z => ((s z).peak (L z) (t z) - center z) / width z)
    (fun z => ((s z).shape (t z)).r / width z)

/-- Entries to price through spacetime. -/
def glass (s : Seat) (t : 𝓡) :=
  (s.grad t, s.X t, s.N t, s.time t, s.shape t, (s.shape t).Q⁻¹, (s.shape t).D⁻¹)

variable [Badge]

section EP

variable [CoupledStages.Calendar]

local notation "d" => CoupledStages.desk CoupledStages.Stage.duo
local notation "p" => CoupledStages.desk CoupledStages.Stage.proto

class WideP : Prop where
  stamp : ∀ x ∈ landI, ∀ b ∈ irange 0 2,
    let L := (scoreI.lane 0).rate b x
    Vintage.Stamp (seatI d x) L 0 widthP meshP (d).U
  glass : ∀ x ∈ landI, ∀ t ∈ (p).U, ∀ w ∈ (p).clock.width t,
    Fare (fun z => LeadingFrame.glass (seatI d x) (t + z * w)) (price 423)
  thirst : ∀ x ∈ landI, ∀ b ∈ irange 0 2, ∀ t ∈ (p).U, ∀ w ∈ (p).clock.width t,
    through (fun z => t + z * w) (fun _ => seatI d x)
      (fun _ => (scoreI.lane 0).rate b x) 0 (fun _ => widthP) (price 423)

end EP

open FinalInsertion.InsertionBounds

wvariable Material.Farm LaunchLabels.Address BufferedCylinder.Day BufferedCylinder.Hall Act Encore
wvariable FinalInsertion.InsertionBounds RP.BannerID VorticityClearance.Cleared

/-- Q lane of the P-lift: read actual seat with P angles aired.
We'll use unchanged lane rate (based, for beacon, on the same static
data as before) and anchor time, but use this seat's peak. -/
def upper (i : Fin 6) (z : Venue PolarPhase.KP) :=
  seat base.launch (frameQ i)
    (line (VorticityClearance.airing (z.2 - RP.banner.theta z.1)) z.1)

def centerQ (i b z) :=
  (upper i z).peak (rateQ i b z.1) (anchorQ base.act i)

def balcony (i) :=
  VorticityClearance.theater.restrict (base.U ×ˢ {z | z.1 ∈ landQ i})

class WideQ : Prop where
  seat (i x) : upper i (x, RP.banner.theta x) = seatQ i x
  scene (i z) : z.1 ∈ landQ i → (upper i z).Good base.U
  anchor (i : Fin 6) : anchorQ base.act i ∈ base.U
  ok (i) : (balcony i).OK
  tag (i) : RP.banner.Tag (base.U ×ˢ landQ i) (fun p => glass (upper i p.2) p.1)
  stamp (i) : ∀ b ∈ irange 0 (topQ i), ∀ z : Venue PolarPhase.KP, z.1 ∈ landQ i →
    let L := rateQ i b z.1
    Vintage.Stamp (upper i z) L (centerQ i b z) (widthQ L) meshQ base.U
  bill (i) : MovingDomain.LineExtensionBound (balcony i).sheet
    (fun p => glass (upper i p.2) p.1) (price 812)
  thirst (i) : ∀ b ∈ irange 0 (topQ i), ∀ p v, MovingDomain.Ray (balcony i).sheet p v →
    let f z := p + z • v
    let L z := rateQ i b (f z).2.1
    through (fun z => (f z).1) (fun z => upper i (f z).2)
      L (fun z => centerQ i b (f z).2) (widthQ ∘ L) (price 812)

end Wide

/-!
## Meter

Intermediate contracts in deriving sale stamps & wide estimates from
the path receipts.
-/

namespace Stamp

/-- Spatial sheets test strictly petite rays. -/
structure Petite {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (S : MovingDomain.Sheet X) : Prop where
  ok : S.OK
  strict : ∀ x ∈ S.dom, ∀ v ∈ S.dir x,
    ∃ r : ℝ, 1 < r ∧ ∀ z : 𝓡, ‖z‖ ≤ r → z • v ∈ S.dir x ∧ x + z • v ∈ S.dom

namespace Almanac
variable (a : Almanac)

abbrev posted := a.tier.fee 306.6 331 351.2

/-- For visit receipts (including shifts of flags). -/
abbrev contrast :=
  a.tier.which (piScale (-2.19)) (piScale (-2.19)) (ki (-0.94))

abbrev cap :=
  a.tier.which (piScale 2.002) (piScale 2.002) (ki 0.822)

abbrev drift :=
  a.tier.which (piScale (-0.14)) (piScale (-0.14)) (ki (-0.108))

abbrev sit := seat a.d.launch

lemma Timed.launch_mem {a : Almanac} (h : a.Timed) : a.d.launch ∈ a.d.U := by
  rw [h.launch, h.same]
  exact h.era.mem

/-! ### One trajectory and Low -/

structure Initial (f : GramTriple) (P : Path) : Prop where
  tilt : Tilt f a.b a.posted
  runs : Runs a.d.U P
  price : ∀ t ∈ a.d.U, Point (a.deep t) (a.Y t) a.posted (P t)

structure Cools (f : GramTriple) (P : Path) : Prop where
  flag : ‖f‖ ≤ small 208
  price : ∀ t ∈ a.d.U, price 500 ≤ a.deep t →
    Point (a.deep t) (a.Y t) (small 208) (P t)

structure Frost (s : Seat) (t u : 𝓡) : Prop where
  wedge : wedge s u = wedge s t
  same (L d) : a.Gauge s L d →
    ∀ p : 𝓡, ‖p - s.peak L d‖ ≤ ‖widthQ L‖ →
      distance s L p u = distance s L p t

/-! ### Active times -/

abbrev visits (S : MovingDomain.Sheet AsymptoticVector3) :=
  Visit a.c.U' S a.shallow (fun t => rise a.h (a.shallow t)) a.posted a.contrast

/-- Static data on a sale land. -/
structure Actors {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (S : MovingDomain.Sheet X) (ε : ℝ) (f : X → GramTriple) : Prop where
  filed : MovingDomain.HasLineExtensionBound S f
  shift : ∀ x ∈ S.dom, ∀ y ∈ S.dom, y - x ∈ S.dir x →
    ‖f y - f x‖ ≤ ε ∧ (f y).x 2 = (f x).x 2
  tilt : ∀ x ∈ S.dom, Tilt (f x) a.b a.posted

/-- Static and aperture data for a run in active times. -/
structure Players (k : Run AsymptoticVector3) (f : AsymptoticVector3 → GramTriple) :
    Prop extends a.Actors k.land a.contrast f where
  good : k.Good
  petite : Petite k.land
  active : k.time.dom ⊆ a.active
  width : ∀ t ∈ k.time.dom, ∀ w ∈ k.time.dir t, ‖w‖ ≤ a.loss⁻¹

/-- A run using a short launch with fewer temporal arcs requested;
spatial shifts at all times instead. Match long launch on active times. -/
structure Session (k : Run AsymptoticVector3)
    (f : AsymptoticVector3 → GramTriple) (P P' : AsymptoticVector3 → Path) : Prop
    extends a.Players k f where
  initial : ∀ x ∈ k.land.dom, a.Initial (f x) (P x)
  air : ∀ x ∈ k.land.dom, ∀ t ∈ k.time.dom, ∀ w ∈ k.time.dir t,
    Air (LeadingFrame.ray (P x) t w) a.posted
  short : a.visits k.land P'
  same : ∀ x ∈ k.land.dom, EqOn (P x) (P' x) a.active

def Sync (S : MovingDomain.Sheet AsymptoticVector3)
    (f : AsymptoticVector3 → GramTriple) (P P' : AsymptoticVector3 → Path) : Prop :=
  ∀ x ∈ S.dom, EqOn (a.sit (f x) (P x)).time (seat a.c.a' (f x) (P' x)).time a.active

abbrev lateFee := a.tier.fee 307 336 511

structure Charges (k : Run AsymptoticVector3) (s : AsymptoticVector3 → Seat) : Prop where
  d : MovingDomain.LineExtensionBound k.sheet (fun p => ((s p.2).frame p.1).d) a.lateFee
  x : MovingDomain.LineExtensionBound k.sheet (fun p => ((s p.2).frame p.1).x) a.lateFee
  iD : MovingDomain.LineExtensionBound k.sheet (fun p => ((s p.2).frame p.1).D⁻¹) a.lateFee
  iq : MovingDomain.LineExtensionBound k.sheet (fun p => ((s p.2).frame p.1).q⁻¹) a.lateFee
  grad : MovingDomain.LineExtensionBound k.sheet (fun p => (s p.2).grad p.1) a.lateFee

/-- Shape and primitive shifts on a sale land. -/
structure Here (S : MovingDomain.Sheet AsymptoticVector3)
    (s : AsymptoticVector3 → Seat) (t : 𝓡) : Prop where
  eta : MovingDomain.LineExtensionBound S (fun x => ((s x).shape t).η) a.cap
  time : MovingDomain.LineExtensionBound S (fun x => (s x).time t) a.cap
  deta : Shift S (fun x => ((s x).shape t).η) a.drift
  dtime : Shift S (fun x => (s x).time t) a.drift
  post : Shift S (fun x => ((s x).shape t).D) a.drift
  lapse : Shift S (fun x => ((s x).shape t).Q) a.drift

/-- Prices for producing Orr geometry. -/
structure Active (k : Run AsymptoticVector3) (s : AsymptoticVector3 → Seat) : Prop where
  here : ∀ t ∈ k.time.dom, a.Here k.land s t
  light : ∀ t ∈ k.time.dom, Light k t s (rateH a.d)

structure Beam (k : Run AsymptoticVector3) (f : AsymptoticVector3 → GramTriple)
    (P : AsymptoticVector3 → Path) : Prop where
  flag : Watch k bars (fun p => f p.2) a.posted
  pose : Watch k bars (fun p => P p.2 p.1) a.posted

abbrev Watched (k : Run AsymptoticVector3)
    (s : AsymptoticVector3 → Seat) := BeaconWatch k bars s (rateH a.d)

def triple (f : Fin 3 → AsymptoticVector3 → GramTriple)
    (P : AsymptoticVector3 → Path) : Fan AsymptoticVector3 where
  axis i p := ((a.sit (f i p.2) (P p.2)).frame p.1).d
  normal p := (P p.2 p.1).1.adjugate.transpose *ᵥ asymptoticUnitVec 2
  grad p := A (P p.2 p.1)

def Turns (S : MovingDomain.Sheet AsymptoticVector3)
    (f : Fin 3 → AsymptoticVector3 → GramTriple) : Prop :=
  ∀ x ∈ S.dom, ∀ i j, i ≠ j →
    a.posted⁻¹ ≤ ‖(f i x).d ⨯₃ (f j x).d‖

/-! ### Wide tests -/

def Deluxe (P : Path) : Prop :=
  ∀ t ∈ a.d.U, ∀ w ∈ a.wide t, Air (LeadingFrame.ray P t w) a.posted

structure Proto (s : Seat) (t w : 𝓡) : Prop where
  glass : Fare (fun z => glass s (t + z * w)) (price 423)
  thirsty (L : 𝓡) : ‖L‖ ≤ price 354 →
    through (fun z => t + z * w) (fun _ => s) (fun _ => L) 0
      (fun _ => widthP) (price 423)

abbrev Roof := NonlinearStack.Venue PolarPhase.KP

def house (S : MovingDomain.Sheet Roof) : MovingDomain.Sheet (𝓡 × Roof) :=
  Run.sheet ⟨⟨a.d.U, a.wide⟩, S⟩

/-- A spatially expensive gallery seat in Q, including shifts
through P angles and the wide temporal arcs. -/
structure Gallery (S : MovingDomain.Sheet Roof) (f : GramTriple) (P : Roof → Path) : Prop where
  petite : Petite S
  initial : ∀ x ∈ S.dom, a.Initial f (P x)
  deluxe : ∀ x ∈ S.dom, a.Deluxe (P x)
  ni : NearlyInternalOn (fun p => P p.2 p.1) (a.d.U ×ˢ S.dom)
  filed : ∀ t ∈ a.d.U, MovingDomain.HasLineExtensionBound S (fun x => P x t)
  shift : ∀ x ∈ S.dom, ∀ y ∈ S.dom, y - x ∈ S.dir x → ∀ t ∈ a.d.U,
    Bill (a.deep t) (a.Y t) a.ink a.ink ((P y t).1 - (P x t).1) ∧
    ‖A (P y t) - A (P x t)‖ ≤ a.ink

/-- Prices of the lane's clock speed on that land. -/
structure Picks (S : MovingDomain.Sheet Roof) (L : Roof → 𝓡) : Prop where
  range : ∀ x ∈ S.dom, ‖L x‖ ∈ Icc 1 (speeds 2)
  filed : MovingDomain.HasLineExtensionBound S L
  shift : ∀ x ∈ S.dom, ∀ y ∈ S.dom, y - x ∈ S.dir x →
    ‖L y - L x‖ ≤ a.ink * ‖L x‖

/-- Glass and bias costs through the old apertures. -/
structure Lift (S : MovingDomain.Sheet Roof) (s : Roof → Seat) : Prop where
  glass : MovingDomain.LineExtensionBound (a.house S) (fun p => glass (s p.2) p.1) (price 812)
  thirsty (d) (L) : d ∈ a.d.U → a.Picks S L →
    (∀ x ∈ S.dom, a.Gauge (s x) (L x) d) →
    ∀ p v, MovingDomain.Ray (a.house S) p v →
      let h z := p + z • v
      through (fun z => (h z).1) (fun z => s (h z).2) (fun z => L (h z).2)
        (fun z => (s (h z).2).peak (L (h z).2) d)
        (fun z => widthQ (L (h z).2)) (price 812)

/-- Intermediate handoff:

* `measured` to the real estimates for script stamps.
* `low` for Damped.
* `active`: from a matched pair of runs to the shape and displacement
  costs needed on active times.
* `watch`, `fan` for additional derivatives & spans in P.
* `day`, `loans` during clearance.
* `proto`, `lifted` for Wide.
-/
structure Meter : Prop where
  measured {f P} : a.Initial f P → a.Measured (a.sit f P)
  low {f P} : a.tier = .K → a.Initial f P → a.Cools f P →
    ∀ t ∈ a.d.U, ∀ u ∈ a.d.U, ‖u - t‖ ≤ Era.low →
    (∀ v ∈ uIcc t u, price 519 ≤ a.deep v) →
    a.Frost (a.sit f P) t u
  day {k f P'} : a.Players k f → a.visits k.land P' →
    ∀ t ∈ a.c.U',
      let R x := (f x).push (P' x t).1
      MovingDomain.LineExtensionBound k.land (fun x => (R x).D⁻¹) (a.loss * a.short) ∧
      MovingDomain.LineExtensionBound k.land (fun x => (R x).q⁻¹) (a.loss * a.short)
  loans {k f P P'} : a.Session k f P P' → a.Charges k (fun x => a.sit (f x) (P x))
  active {k f P P'} : a.Session k f P P' → a.Sync k.land f P P' →
    a.Active k (fun x => a.sit (f x) (P x))
  watch {k f P P'} : a.Session k f P P' → a.Beam k f P →
    a.Watched k (fun x => a.sit (f x) (P x))
  fan {k} {f : Fin 3 → AsymptoticVector3 → GramTriple} {P P'} :
    (∀ i, a.Session k (f i) P P') → a.Turns k.land f →
    (a.triple f P).Fit k ∅ (rateH a.d)
  proto {f P} : a.tier = .E → a.Initial f P → a.Deluxe P →
    ∀ t ∈ a.d.U, ∀ w ∈ a.wide t, Proto (a.sit f P) t w
  lifted {S f P} : a.tier = .K → a.Gallery S f P → a.Lift S (fun x => a.sit f (P x))

end Almanac

class MeterLaw : Prop where
  get {a : Almanac} : a.Timed → a.Meter

end Stamp

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
