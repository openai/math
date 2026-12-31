module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Projection
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Exposure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Display
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField Set Cadence ChamberPackets
open BufferedCylinder (Day Hall)
open LaunchLabels (Address)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-! ## Dates and poses -/

section
open VX Relay
section
variable [Scale]

class Matinee [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
    [WindingPlacement.Interlude] [Theater] : Prop where
  enter : Theater.enter = t2.gate nodeF
  pivot : Theater.pivot = t2.gate nodeV
  meet : Theater.meet = Theater.pivot - cpowN (-p.S 209)
  depth : Theater.depth = d₂ true 0

class Venue [Theater] [Helm] [Inventory] : Prop where
  flux : Theater.actual.η = Helm.ship.flux
  Y (z) : Theater.actual.Y z =
    Inventory.y.Y (z.1, z.2.1, z.2.2 - Helm.deck.phase z.2.1)
  F (z) : Theater.actual.F z =
    Inventory.y.F (z.1, z.2.1, z.2.2 - Helm.deck.phase z.2.1)

class Zoom [Helm] [Telephoto] : Prop where
  focus : Telephoto.focus = Helm.ship.focus

end

theorem render : WStep (BufferedCylinder.Day BufferedCylinder.Hall
    Act Encore WindingPlacement.Interlude Helm Inventory)
    (Theater Matinee : Venue) := by
  filter_upwards with p
  intros
  let g : Theater := {
    enter := t2.gate nodeF
    pivot := t2.gate nodeV
    meet := t2.gate nodeV - cpowN (-p.S 209)
    depth := d₂ true 0
    actual := {
      η := Helm.ship.flux
      Y := fun z => Inventory.y.Y (z.1, z.2.1, z.2.2 - Helm.deck.phase z.2.1)
      F := fun z => Inventory.y.F (z.1, z.2.1, z.2.2 - Helm.deck.phase z.2.1)
    }
  }
  exact ⟨g, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, fun _ => rfl, fun _ => rfl⟩⟩

theorem zoom : WStep (Helm) (Telephoto : Zoom) := by
  filter_upwards
  intros
  let f : Telephoto := ⟨Helm.ship.focus⟩
  exact ⟨f, ⟨rfl⟩⟩

end

open Inventory Cage MovingDomain LayerGeneration

/-!
## Action and the stove interface

The zero-offset field is carried to the sleeve as
a compact vorticity. For each ignition (scalar-potential
variation) pass its compatible warm impulse; the handoff
locker need only know the positions of the through-ink region
at that one instant. No column issuance or ignition selection here.
-/

section
open VX Entry

section
variable [Scale] [Inventory]

/-- Sleeve of sections; at offset zero this is `action`. -/
abbrev sleeve := VV.seat y

/-- Carried flux in physical components, on labels. -/
def carried (β : Ang) (t : 𝓡) (x : AsymptoticVector3) := y.F (t, x, β) *ᵥ l.η (x, β)

abbrev action : SupplementaryPaths.Motion := VV.seat y 0

def vortex (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  MovingDomain.put Ω (MovingDomain.freeze action t)
    (MovingDomain.curlAt (MovingDomain.freeze action t)
      (MovingDomain.freeze (MovingDomain.dot action) t))

class Sight [Basin] : Prop where
  vortex_eq : Basin.ω = vortex

end

theorem sight : WStep (Inventory) (Basin : Sight) := by
  filter_upwards
  intros
  let b : Basin := ⟨vortex⟩
  exact ⟨b, ⟨rfl⟩⟩

section

variable [Scale] [Inventory] [Spotlight] [View]
open View Spotlight

/-- Warm and sleeve claims use the same vorticity.
In particular there is no overlap error. -/
class Flame [Basin] : Prop where
  same : fire.w = Basin.ω

variable [Address] [BufferedCylinder.Day] [Act] [Marker] [Material.Farm]
variable [StableCascade.Width] [Register]

abbrev Impulse := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Warm spark with this launch. -/
def burn (ψ : Shape) (g : Impulse) : Spark :=
  { ψ := Register.split ψ, π := g }

variable [Params] [Stage]

/-- The through-ink hypothesis uses the launch and the support
of the impulse on the actual delivery. -/
structure Carries (ψ : Shape) (g : Impulse) : Prop where
  reg : S.Collar fun J => RegularOn (Function.uncurry g) (J ×ˢ univ)
  through {t} : t ∈ S.I → Function.support (g t) ⊆ MovingDomain.freeze action t '' ink
  start : ∀ x ∈ ink,
    (MovingDomain.frame action (S.s, x))ᵀ *ᵥ g S.s
      (action (S.s, x)) = atPhase ψ 0 x • asymptoticUnitVec 2
  eqn {t} : t ∈ S.I → ∀ y,
    dirDerivWithin univ 1 (g · y) t + dirDerivWithin univ (S.v fire t y) (g t) y +
      (jacobianWithin univ (S.v fire t) y)ᵀ *ᵥ g t y =
      crossProduct (NearlyInternal.cLeray (g t) y) (fire.w t y)

variable [Room] [Gates] [FourierSynthesis.Machine]

/-- Through ink: stove velocity, carried vorticity, frame price, and sparks. -/
class Ignitable : Prop where
  cauchy {t} : t ∈ S.I → ∀ x ∈ arena,
    fire.w t (action (t, x)) = MovingDomain.frame action (t, x) *ᵥ l.η (x, 0)
  rides {t} : t ∈ S.I → ∀ x ∈ arena,
    MovingDomain.dot action (t, x) = S.v fire t (action (t, x))
  /-- Expense through ink after the 897 wall. -/
  dim : ∀ t ∈ S.I, ‖S.R t‖ ≤ Cargo.fee 897 →
    ∀ x ∈ ink, ‖MovingDomain.frame action (t, x)‖ ≤ Cargo.fee 898
  lights {ψ g} : Letter ψ → Carries ψ g →
    Lights S fire (burn ψ g) ∧
    Engraved S (Register.encode ψ) (burn ψ g).ψ ∧
    ∀ y, g S.f y ≠ 0 → y ∈ locker

variable [Nominal]

class Bulb : Prop where
  ψ : fire.ψ = Register.split Nominal.picture.potential
  locker : locker = MovingDomain.freeze action S.f '' ink

end

theorem focusLamp : WStep
    (Inventory Basin Address BufferedCylinder.Day Act Marker Material.Farm
    View Room Stage Gates Nominal Register)
    (Spotlight Flame : Bulb) := by
  filter_upwards
  intros
  let k : Spotlight := {
    fire := ⟨Basin.ω, Register.split Nominal.picture.potential⟩
    locker := MovingDomain.freeze action View.S.f '' ink
  }
  exact ⟨k, ⟨rfl⟩, ⟨rfl, rfl⟩⟩

end

/-! ## Projection identities -/

section
open ReturnCalibration

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Act] [Encore] [Material.Farm]
variable [Inventory]

class StageSet [Tracery] [WindingPlacement.Interlude] : Prop where
  arena_eq : Ω = arena
  screen : s = Tracery.screen
  interval : I = VV.Carriage.suffixTime
  depth : R = d₂ true 0

variable [Nominal] [Room] [Stage] [Gates] [Handoff] [Projector]

class Review : Prop where
  movie : y.Y = (Projector.movie 0).Y
  stream : l.stream = fun (x, β) => Nominal.picture.start β x
  flux (x β) : l.η (x, β) = flux Nominal.picture.potential β x

/-- The source for emission accounting is exactly that given by
this movie (with its launch ramp). Thus throughout the chamber,
it is exactly the wind from this basin. -/
class Recalled [Coupon] [Basin] : Prop where
  ramp {t} : t ∈ (LaunchDepth.Track.screen t2) 0 →
    Coupon.forecast t = SupplementaryPaths.light₂ 0 t • Basin.wind t
  late {t} : t ∈ VV.Carriage.suffixTime →
    Coupon.forecast t = Basin.wind t

end

section
wvariable BufferedCylinder.Day BufferedCylinder.Hall Encore Act WindingPlacement.Interlude
  Address LaunchDepth.Cabinet Material.Farm
  Filtered Tracery Handoff Stage Nominal Projector Inventory View Ticket

open Tracery Projector

class Printed : Prop where
  y : Inventory.y = cart.movie tour
  paint : cart.PaintedTrue screen tour
  sees : cart.Sees screen tour l

end

section
open Nominal Projector

theorem active_arena [Scale] [Address] [BufferedCylinder.Day] [Act] [Material.Farm] :
    active ⊆ arena :=
  inter_subset_left.trans (yard_mono (by norm_num))

wvariable Review

theorem sleeve_eq (β) : sleeve β = VV.seat (Projector.movie 0) β := by
  funext z
  simp only [sleeve, VV.seat, Review.movie]

wvariable Playing

theorem sleeve_patch {i} (hi : i ≤ nodeV) {t} (ht : t ∈ VV.route.patch 0 i)
    {x} (hx : x ∈ arena) (β) :
    sleeve β (t, x) = picture.piece β i (t, (tour.rotor i).send x) :=
  (congrFun (sleeve_eq β) (t, x)).trans (Playing.patch 0 hi ht hx β)

theorem sleeve_piece {i} (hi : i ≤ nodeV) (β) :
    EqOn (sleeve β) (picture.piece β i) (VV.route.patch 0 i ×ˢ active) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have a := active_arena hx
  rw [sleeve_patch hi ht a, (Playing.rolls 0).here hi ⟨a, hx.2⟩]
  rfl

end

open ReturnCalibration in
theorem recall : WStep (HarmonicTransfer.FarApart GridOK Routes Footage Playing StageSet Review Sight)
    (: Recalled) := by
  filter_upwards
  intros
  have play : action = _ := sleeve_eq 0
  have ramp {t} (ht : t ∈ (LaunchDepth.Track.screen t2) 0) :
      Coupon.forecast t = SupplementaryPaths.light₂ 0 t • Basin.wind t := by
    rw [Footage.forecast, Playing.source 0 ht, Basin.wind, Sight.vortex_eq,
      vortex, StageSet.arena_eq, play]
    rfl
  refine ⟨ramp, fun {t} ht => ?_⟩
  have top : nodeF ≤ t2.m := GridOK.f.lt.le
  have h : t ∈ (LaunchDepth.Track.screen t2) 0 := by
    refine ⟨ht.1, ?_⟩
    rw [Routes.routes₂.path (Nat.zero_le _)]
    exact Or.inr (Routes.routes₂.suffix_anti (Nat.zero_le _) top ht.2)
  rw [ramp h, SupplementaryPaths.lighting₂.full_suffix GridOK.timed₂ GridOK.f.pos top ht.2, one_smul]

/-! ## Claims on the full screen -/

open View NonlinearStack

section
variable [Scale] [p : Params] [Inventory]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Encore] [Act] [Material.Farm]

abbrev showTime := LaunchDepth.Track.screen t2 0

/-- Motion. Incompressibility, occupancy and Cauchy vorticity.
Through the full screen (including outside the warm/chamber times). -/
class Dancers : Prop where
  times : IsOpen showTime
  place (β) : MovingDomain.Move (showTime ×ˢ arena) (sleeve β)
  size {t x} : t ∈ showTime → x ∈ arena → ∀ β, ‖sleeve β (t, x)‖ ≤ 1
  spin {t x} : t ∈ showTime → x ∈ arena → ∀ β,
    MovingDomain.curlY (sleeve β) (MovingDomain.dot (sleeve β)) (t, x) = carried β t x

/-- Physical field and equation at offset zero, also through the full screen. -/
class LiveSound [Basin] [Repinning.Base] [ReturnCalibration.Coupon] : Prop where
  reg : RegularOn (Function.uncurry Basin.ω) (showTime ×ˢ univ)
  cover {t} : t ∈ showTime → Function.support (Basin.ω t) ⊆ MovingDomain.freeze action t '' arena
  flux {t x} : t ∈ showTime → x ∈ arena → Basin.ω t (action (t, x)) = carried 0 t x
  rides {t x} : t ∈ showTime → x ∈ arena →
    MovingDomain.dot action (t, x) = (weather + Basin.wind) t (action (t, x))
  steers {t} : t ∈ showTime → ∀ v,
    (∀ x ∈ arena, MovingDomain.dot action (t, x) = v (action (t, x))) → Driven Basin.ω t v

/-- Early coverage. Gate launch and ambient. -/
class LeadIn [Address] [LaunchDepth.Cabinet]
    [Repinning.Base] [ReturnCalibration.Coupon] : Prop where
  anchor : EqOn (MovingDomain.freeze action t2.launch) (WindingPlacement.gate₂ 0) active
  ambient {t} : t ∈ showTime → t ∈ (LaunchDepth.Track.toGate t2) nodeV →
    weather t = VJet.ceval (t2.whole.cmd t)

variable [Address] [WindingPlacement.Interlude]

abbrev mainDepth := d₂ true 0

/-- Placement-speed graph (image of labels) at a snapshot. -/
def still (U : Set AsymptoticVector3) (Z : SupplementaryPaths.Motion) (t : 𝓡) :=
  (fun x => (Z (t, x), MovingDomain.dot Z (t, x))) '' U

open Nominal in
/-- Full-time prices and the changeover: transported on extra legs through
the pivot (so with frame estimates); match to the virtual placement after,
as needed for the hearth near the end. -/
class Credits [Stage] [Nominal] : Prop where
  strain {t x} : t ∈ showTime → x ∈ arena → ∀ β, ‖MovingDomain.strainY (sleeve β) (t, x)‖ ≤ stretch
  deep {t x} : t ∈ showTime → t ≤ onset + 3 * cpowN (-p.S 208) →
    x ∈ arena → ∀ β, ‖carried β t x‖ ≤ Guard.micro 310
  early {t x} : t ∈ showTime → t ∈ (LaunchDepth.Track.toGate t2) nodeV →
    x ∈ arena → ∀ β, ‖carried β t x‖ ≤ VR.bill 810 / mainDepth t
  frame {t x} : t ∈ showTime → t ∈ (LaunchDepth.Track.toGate t2) nodeV →
    x ∈ active → ∀ β, ‖Geo.bar (mainDepth t) (y.F (t, x, β))‖ ≤ VR.bill 810
  same {t} : t ∈ Ports.hours ∩ (LaunchDepth.Track.suffixBand t2) nodeV →
    still arena action t = still arena (picture.station 0) t

end

/-! ## Timeline -/

open Slot (last)

wvariable GridOK

lemma launch_pos : 0 < t2.launch :=
  (show (0 : 𝓡) < 0.28 by norm_num).trans GridOK.launch₂

lemma launch_lt_F : t2.launch < t2.gate nodeF :=
  GridOK.timed₂.laws.launch_lt GridOK.f.lt.le

lemma F_lt_V : t2.gate nodeF < t2.gate nodeV :=
  GridOK.timed₂.laws.gate_lt GridOK.fv GridOK.v.lt.le

lemma V_lt_neck : t2.gate nodeV < neck :=
  (GridOK.timed₂.laws.gate_lt GridOK.v.lt le_rfl).trans_eq GridOK.finish₂

lemma V_lt_last : t2.gate nodeV < Slot.last :=
  (V_lt_neck.trans GridOK.neck_lt).trans
    ((show (0.295 : 𝓡) < 1 by norm_num).trans Slot.one_lt_last)

lemma all_show : Icc t2.launch Slot.last ⊆ showTime := fun _ ht =>
  ⟨Ports.Icc_subset_hours ⟨launch_pos.le.trans ht.1, ht.2⟩,
    subset_thicken (Real.exp_pos _) (GridOK.timed₂.laws.start_zero.trans_le ht.1)⟩

omit [GridOK] in
lemma ord_show : showTime.OrdConnected :=
  Ports.hours_ord.inter (LaunchDepth.Track.ord_path t2 0)

section
wvariable Scene

lemma stove_show : S.I ⊆ showTime :=
  (Icc_subset_Icc Scene.s.ge (Scene.f.trans_lt (F_lt_V.trans V_lt_last)).le).trans all_show

omit [GridOK] in
lemma stove_F : S.I ⊆ (LaunchDepth.Track.toGate t2) nodeF := fun _ h =>
  subset_thicken (Real.exp_pos _) (h.2.trans_eq Scene.f)

lemma stove_V : S.I ⊆ (LaunchDepth.Track.toGate t2) nodeV := fun _ h =>
  subset_thicken (Real.exp_pos _) ((h.2.trans_eq Scene.f).trans F_lt_V.le)

end

wvariable ReelClock.Scheduled

lemma chamber_show : ReelClock.span ⊆ showTime :=
  (Icc_subset_Icc (launch_lt_F.trans_eq ReelClock.Scheduled.entrance.symm).le
    ReelClock.Scheduled.finish.le).trans all_show

end PressureFeedback.FinalInsertion.Gallery

end

end OAI.MathematicalPhysics.NavierStokes
