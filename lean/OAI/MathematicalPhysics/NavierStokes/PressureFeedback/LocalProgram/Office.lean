module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureEstimateForMarkedLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalProgram
open Analysis.AsymptoticField Set PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-! ## Geometry for issuance -/

/-- The issuing office. Geometry fixed before KH aperture issue. -/
class Office where
  venue : Venue
  smooth : Vie
  cleared : Cut

open Office Ports

section
variable [p : Params]

structure Space (t : 𝓡) (y : AsymptoticVector3) : Prop where
  unit : ‖y‖ ≤ 1
  room : t ∈ exposure → ‖Slot.rStar‖ ≤ ‖y - Slot.center t‖

/-- Width for smooth moment profiles on the office collar. -/
def beat (t : 𝓡) := reach t / cost 543
def pink := Drum.temp (Icc (hand (-12)) (hand 32))
  (fun _ => {s | ‖s‖ ≤ ‖margin‖}) ∅ ∅ 0

variable [Office] [Clock]
open Clock

abbrev hoursOn : Set 𝓡 := venue.b.U

abbrev sky : Vie := cleared.v.g
abbrev Ω : Set AsymptoticVector3 := venue.b.Ω

class Compare : Prop where
  matchup : Matchup venue smooth cleared
  y : Tab (comparison.box venue.b) (sky.Y - smooth.Y) (fine ^ 2)
  density : Tab (comparison.box venue.b) (sky.density - smooth.density) (fine ^ 2)
  hours : hoursOn ⊆ hours
  smooth_space : ∀ x ∈ venue.b.dom, Space x.1 (smooth.Y x)
  clears : ∀ x ∈ venue.b.dom, Space x.1 (sky.Y x)

/-- Smooth-side velocity and the label for gauge evaluation. -/
class Velocity : Prop where
  det : EqOn smooth.density 1 venue.b.dom
  strain : EqOn smooth.A (MovingDomain.strainY smooth.Y) venue.b.dom
  dot : Tab (sunny.box venue.b) (PressureLaw.dot smooth.Y) (cost 545)
  pink : Tab (pink.box venue.b) smooth.A PressureLaw.startup
  fixed_label : ∃ x ∈ Ω, ∀ t ∈ hoursOn, parcel t = smooth.Y (t, x)

open ReferenceMotion Cadence

section Heritage
open BufferedCylinder Material

variable [Farm] [Plate] [BufferedCylinder.Day] [Hall]

/-- Smooth inherits reference yards and the parcel follows the
reference motion closely. -/
class Roots : Prop where
  gate : ∃ i ≠ 0, i ≤ t1.m ∧ hoursOn ⊆ common i ∧ toll i ≤ cost 539
  retains : ∀ r ≤ (7.6 : ℝ), ∀ t ∈ hoursOn,
    (smooth.shot t).Y '' yard r = Plate.seen 0 t r
  trail : ∃ x ∈ yard 1, ∀ t ∈ hoursOn,
    ‖parcel t - Plate.y 0 (t, x)‖ ≤ (cost 305)⁻¹ ∧ parcel t ∈ Plate.seen 0 t 1
  pace : ∀ t ∈ hoursOn,
    Moments.Paid False (Moments.steps (beat t)) 1 parcel t (cost 540)

class Belts : Prop where
  yard_eq : Ω = yard 7.6
  inner : yard 6.45 ⊆ venue.R
  outer : venue.R ⊆ yard 6.5
  belt : yard 6.95 ⊆ venue.Q
  vortex : venue.b.Holds (yard 6.4) smooth.B

end Heritage

/-- Smooth velocity decomposition and ambient currency. -/
class Credit [Return.Baseline] [Repinning.Base] : Prop where
  pack : ∃ (d : Dial) (z : Repinning.Pack), d.OK ∧ Repinning.Cheap d z ∧
    ∀ t ∈ hoursOn,
      MovingDomain.Velocity Ω venue.R (smooth.shot t).Y (slice (PressureLaw.dot smooth.Y) t)
        (z.ambient t ∘ (smooth.shot t).Y)

end

/-! ## Clock calibration -/

section
open Cadence BufferedCylinder WindingPlacement Clock

variable [Params]

def strip := Icc (hand (-14)) finish

class Late [Clock] [Material.Farm] [ReferenceMotion.Plate] : Prop where
  reg : RegularOn parcel strip
  standard : ∀ t ∈ strip,
    JetBound {s | ‖s‖ ≤ Ports.reach t / cost 540} parcel t 1
  low : ∀ t ∈ strip, t ≤ hand 32 →
    JetBound {s | ‖s‖ ≤ ‖margin‖} parcel t 1
  slope : ∀ t ∈ strip, ‖dirDerivWithin univ 1 parcel t‖ ≤ cost 540
  shadow : ∃ x ∈ yard 1, ∀ t ∈ strip,
    ‖parcel t - ReferenceMotion.Plate.y 0 (t, x)‖ ≤ (cost 305)⁻¹

/-- The weight is for prefix response estimates, matched at V launch. -/
class Synced [Clock] [BufferedCylinder.Day] [Hall] [Act] [Encore] [Interlude] : Prop where
  beginI : beginI = t1.gate nodeB
  weight (t) : Clock.weight t = d₂ true nodeV t ^ (1.3 : ℝ)

end

/-! ## Program issued -/

/-- Channel family and its inputs. -/
class Switch [Params] where
  ι : Type
  port : Index ι
  σ : Type
  slot : Index σ
  /-- The signal is used with plays, or for near-internal mapping
  claims with near-internal families. -/
  signal : Line → σ → 𝓡

attribute [implicit_reducible, instance] Switch.port Switch.slot

variable [Params] [Switch]
open Switch

class Switch.OK : Prop where
  indexed : ‖Index.size σ‖ ≤ cost 675
  varies {β} : NearlyInternal β → Varies (signal β)
  ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {β : X → Line} :
    NearlyInternal (Function.uncurry β) →
    NearlyInternalOn (fun p => signal (β p.1) (Index.decode p.2))
      (univ ×ˢ (Index.count σ).idx)
  add {β γ} : NearlyInternal β → NearlyInternal γ → signal (β + γ) = signal β + signal γ
  smul (c : 𝓡) {β} : NearlyInternal β → signal (c • β) = c • signal β
  play {β d} : Play β d → ∀ j, ‖signal β j‖ ≤ d

/-- Sensor and actor prescriptions. -/
class Program where
  panel : Panel ι σ

variable [Office] [Program]
open Program

class Program.OK : Prop where
  qualifies : panel.OK venue cleared

/-! ## Booking and staging -/

open Relay Panelist

/-- The office prepares the venue and the cleared geometry before
a booking is made. After booking (and after Helm), we work also with
the whole stage. -/
class Floor where
  low : Loop
  hat : AsymptoticVector3 → AsymptoticVector3

section
variable [Clock] [Floor] [Helm]

def front : Stage := ⟨venue, sky, Floor.low, Clock.weight, across, here, Floor.hat⟩
def side : Stage := { front with desk := skim }

/-- Cleared stages after the world appointment. -/
class Permission : Prop where
  beginI : front.low.a = Clock.beginI
  whole : front.Whole cleared
  side : side.OK
  pose : Tab ((front.pose front.late).box front.b) sky.Y 1
  late : Tab (front.highLate.box front.b) sky.Y 1
  soft : Tab (front.soft.box front.b) sky.Y 1
  clears : ∀ x ∈ front.b.slab front.all, Space x.1 (sky.Y x)

end

variable [Floor] [Clock] [Helm] [Panelist]

/-- After booking: stress law per the pressure film prescription. -/
class Booked : Prop where
  film : ∃ (α : Type) (_ : Index α) (f : Film α σ), f.OK front ∧
    f.Sync front panel cleared ∧
    ∀ β M S, native β M S → f.law front (signal β) M S

end PressureFeedback.LocalProgram

end

end OAI.MathematicalPhysics.NavierStokes
