module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.StagecastCurrency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsLap

/-!
# Basic control on the relay's zones

See ADS `rgeo` (footprints, separator) and `rattach` (exposed
shoulder scores and sweep zones).

This is an interface to *one year of scores*, leaving all the questions
about what the score regions actually cover, or which pencils go where,
for higher layers of the construction. See `Story`, `Facet.Low`. We
want to be able to:

* render the score data or lift with viewer parameters varying;
* preserve time-shift symmetries (also with viewer parameters varying);
* in a stationary setting, preserve rotation and reversal symmetries
  — judiciously: only on certain scores, in particular stopping
  before the polar layer;
* guarantee some disk thickness of the footprints (allow these to have
  corners, using halo thresholds), sweep zones, renewal regions, …

The actual tests for footprints, etc. are of course to further
involve arena conditions, and to deal also with earlier, non-relay
layers of pencils.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc
open AxK Silo
open Room (Pin)
open Room.Zones (capped)
open D.Geo (AtLeast)

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Condition for a time symmetry. -/
structure Tick (b : Brochure) (v w t : K) : Prop where
  nom (x) : b.nom w (shiftT t x) = b.nom v x
  x (t' R φ) : (b.ledger w).graze.x (t' + t) R φ = (b.ledger v).graze.x t' R φ
  ζ (t' R φ) : (b.ledger w).graze.ζ (t' + t) R φ = (b.ledger v).graze.ζ t' R φ
  a (t' φ) : (b.ledger w).graze.a (t' + t) φ = (b.ledger v).graze.a t' φ

/-- Condition for extra symmetries. -/
structure Still (b : Brochure) : Prop where
  toric (v x) : ToricAt (b.nom v) x
  rev (v x) : ReversibleAt (b.nom v) x
  const (v w) : b.nom v = b.nom w
  blank (v) : (b.ledger v).graze = .blank

omit [Block] in
theorem Still.tick {b : Brochure} (h : Still b) (v w t : K) : Tick b v w t where
  nom x := by
    rw [h.const v w]
    exact (h.toric _ _).time _
  x := by intros; rw [h.blank, h.blank]; rfl
  ζ := by intros; rw [h.blank, h.blank]; rfl
  a := by intros; rw [h.blank, h.blank]; rfl

/-! ## Widths -/

/-- Width for renewal. -/
abbrev awl (b : Brochure) : ℝ :=
  if b.slip.age = 0 then b.slip.x * c 75 else b.slip.old * c 77.5

/-- Base width with spectator motion; also width `p` with spectator fixed. -/
abbrev rock (b : Brochure) (p : ℝ) (x y : Pin) : Prop :=
  Price (b.slip.x * c 99) (y - x) ∨ (y.1 = x.1 ∧ Price p (y.2 - x.2))

/-- Same tests at thresholds in the indicated range. -/
structure Tests (t : ℝ) (x y : K) : Prop where
  cap {a} : a ∈ Set.Icc (-17.6) t → (capped x a ↔ capped y a)
  ge {a} : a ∈ Set.Icc (-17.6) t → (AtLeast x a ↔ AtLeast y a)

/-! ## Separator profiles -/

variable [Grain] [Peaks] [Loom] [Facia]

-- The abbreviations here are to shorten only; terms at other
-- interfaces might have different names.

abbrev chart (b : Brochure) (v : K) := Loom.atlasK b.print (b.ledger v)
abbrev relief (b : Brochure) (v : K) := Facia.facetsK b.print (b.ledger v)
abbrev reliefX (b : Brochure) (v : K) := Facia.treatK b.print (b.ledger v)

/-- Height profile as function on space. -/
def peak (x : KV 4) : K :=
  Peaks.peakK (x 3 / max 2 (Hall.radius x))

def back (b : Brochure) (v : K) (x : KV 4) : K :=
  b.hall.R x - (chart b v).sep x

/-- Range, variation and symmetry of separator profiles. -/
structure Profile (b : Brochure) (f : KV 4 → K) : Prop where
  range (x) : f x ∈ Set.Icc 0.115 0.245
  lip (x y) : b.hall.s * |f x - f y| ≤ 0.01 * Cart.size (x - y)
  lifts : Lifts f
  time (t x) : f (shiftT t x) = f x
  rot (z x) : f (AxK.rot z x) = f x
  rev (x) : f (AxK.rev x) = f x

/-! ## Representation -/

structure Reprint (b : Brochure) (v : K) (l : Hy (Ledger ℝ)) : Prop where
  atlas : (chart b v).Link (Loom.atlasRaw b.print l)
  facet (P) : (relief b v P).Link (Facia.facetsRaw b.print l P)
  treat : Models (reliefX b v) (Facia.treatRaw b.print l)

structure Reprints (b : Brochure) : Prop where
  through (j) : Lifts (fun x : Pin => (chart b x.1).through j x.2)
  hi : Lifts (fun x : Pin => (chart b x.1).hi x.2)
  lo : Lifts (fun x : Pin => (chart b x.1).lo x.2)
  twin : Lifts (fun x : Pin => (chart b x.1).twin x.2)
  wide : Lifts (fun x : Pin => (chart b x.1).wide x.2)
  sep : Lifts (fun x : Pin => (chart b x.1).sep x.2)
  depth (P) : Lifts (fun x : Pin => (relief b x.1 P).depth x.2)
  retreat (P) : Lifts (fun x : Pin => (relief b x.1 P).retreat x.2)
  eye (P) : Lifts (fun x : Pin => (relief b x.1 P).eye x.2)
  score (P) : Lifts (fun x : Pin => (relief b x.1 P).score x.2)
  normal (P) : Lifts (fun x : Pin => (relief b x.1 P).normal x.2)
  treat : Lifts (fun x : Pin => reliefX b x.1 x.2)

/-! ## Symmetries -/

structure Echoes (b : Brochure) (v w : K) (x y : KV 4) : Prop where
  through (j) : (chart b w).through j y = (chart b v).through j x
  hi : (chart b w).hi y = (chart b v).hi x
  lo : (chart b w).lo y = (chart b v).lo x
  twin : (chart b w).twin y = (chart b v).twin x
  wide : (chart b w).wide y = (chart b v).wide x
  sep : (chart b w).sep y = (chart b v).sep x
  depth (P) : (relief b w P).depth y = (relief b v P).depth x
  retreat (P) : (relief b w P).retreat y = (relief b v P).retreat x
  eye (P) : (relief b w P).eye y = (relief b v P).eye x
  score (P) : (relief b w P).score y = (relief b v P).score x
  normal (P) : (relief b w P).normal y = (relief b v P).normal x
  treat : reliefX b w y = reliefX b v x

/-- More limited symmetry. -/
structure SoftEcho (b : Brochure) (v : K) (x y : KV 4) : Prop where
  through {j} : j ≤ 8 → (chart b v).through j y = (chart b v).through j x
  twin : (chart b v).twin y = (chart b v).twin x
  treat : reliefX b v y = reliefX b v x
  lo : b.hall.R x ≤ 0.112 → max (-10) ((chart b v).lo y) = max (-10) ((chart b v).lo x)

/-! ## Control of the scores -/

structure Widths (b : Brochure) : Prop where
  through {x y : Pin} : Price (b.slip.x * c 99) (y - x) →
    ∀ j, Tests 17.6 ((chart b x.1).through j x.2) ((chart b y.1).through j y.2)
  panel {x y} : rock b (b.slip.x * c 92) x y →
    ∀ P : Panel, Tests 17.6 (P.read (chart b x.1) x.2) (P.read (chart b y.1) y.2)
  twin {x y} : rock b (awl b) x y →
    Tests 12 ((chart b x.1).twin x.2) ((chart b y.1).twin y.2)
  treat {x y} : rock b (awl b) x y →
    Tests 12 (reliefX b x.1 x.2) (reliefX b y.1 y.2)
  level {x y} : Price (b.slip.x * c 99) (y - x) →
    |b.hall.level y - b.hall.level x| ≤ b.hall.d ^ s 630 / 100

/-- Basic guarantees on a year of scores. -/
structure FrameSafe (b : Brochure) : Prop where
  lifts : Reprints b
  link {v} {l : Hy (Ledger ℝ)} : (b.ledger v).Link l → Reprint b v l
  width : Widths b
  peak : Profile b Wallet.peak
  back (v) : Profile b (Wallet.back b v)
  eye (v P x) : (relief b v P).eye x ∈ Set.Icc 0 1
  retreat (v P x) : 0 < (relief b v P).retreat x
  score (v P x) :
    (relief b v P).score x = (relief b v P).depth x / (relief b v P).retreat x
  mono (v x) : Monotone (fun j => (chart b v).through j x)
  range (v j x) : (chart b v).through j x ∈ Set.Icc (-75) 20
  small (v) {j} : j < 3 → ∀ x, (chart b v).through j x = -75
  big (v) {j} : 9 ≤ j → (chart b v).through j = (chart b v).through 9
  echo {v w t} : Tick b v w t → ∀ x, Echoes b v w x (shiftT t x)
  rot : Still b → ∀ v z x, SoftEcho b v x (AxK.rot z x)
  rev : Still b → ∀ v x, SoftEcho b v x (AxK.rev x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
