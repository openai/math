module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Loop
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalProgram
open Analysis.AsymptoticField Set PressureLaw Ports Relay
open scoped FastCol

variable [Scale]

/-! ## Input charges -/

section
variable [base : Params]

/-- Slot path point used for the late gauge. -/
abbrev Path := 𝓡 → AsymptoticVector3

abbrev cavity := Icc (1 : 𝓡) finish

/-- Price on a target signal (in this slot's time coordinate). -/
structure Play (β : Line) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  reg : Regular β
  size : ∀ t ∈ span, ‖β t‖ ≤ d
  lip : ∀ s ∈ span, ∀ t ∈ span, ‖β t - β s‖ ≤ cost 590 * ‖t - s‖ * d

theorem Play.zero {d : ℝ} (hd : 0 ≤ d) : Play 0 d := by
  refine ⟨hd, .const _, by simp [hd], fun _ _ _ _ => ?_⟩
  simp only [Pi.zero_apply, sub_self, norm_zero]
  positivity

/-- NI scalar majorant. In addition to the ordinary price `d`, one can
pay a smaller price `m` for total mass. -/
structure Cover (l r : 𝓡) (f : Line) (d m : ℝ) (w : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn w (Icc l r)
  nonneg : ∀ t ∈ Icc l r, 0 ≤ w t
  major : ∀ t ∈ Icc l r, ‖f t‖ ≤ ‖w t‖
  mass : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
    ‖intervalIntegral s t w‖ ≤ (‖t - s‖ ⊔ peak (-0.20)) * d
  total : ‖intervalIntegral l r w‖ ≤ m

/-- Smooth input with peak allowance. -/
structure Tone (l r : 𝓡) (f : Line) (d m : ℝ) : Prop where
  reg : Regular f
  bound : ∀ t ∈ Icc l r, ‖f t‖ ≤ peak 0.66 * d
  cover : ∃ w, Cover l r f d m w

/-- Clean input (regular and singular lines, actuator target). Warm start: extend by zero
backwards from `PressureLaw.start` for usage on the launch interval.

We can use `m < d` (with this better total mass bound) when only the singular input is used,
to see specifically its contribution to outward emissions. -/
structure Clean (parcel : Path) (h j β : Line) (d m : ℝ) : Prop where
  floor : 0 ≤ m
  price : m ≤ d
  actuator : Play β d
  solo : m < d → h = 0 ∧ β = 0
  regular : Tone start finish h d d
  singular : Tone start finish j d m

  onset : h start = 0
  jzero : ∀ t ∈ span, t ≤ 1 → j t = 0
  tag : ∀ t ∈ span, Active t → ‖h t‖ ≤ d ∧ ‖j t‖ ≤ d
  anchor : ∀ t ∈ span, HarmonicTransfer.Slot.regField (h t) (parcel t) = 0

abbrev tailI : 𝓡 := hand (-1)

/-- Against low-price time tests. -/
def TestsZero (l r : 𝓡) (f : Line) : Prop :=
  ∀ k : Loop, k.a = l → k.b = r → k.width = Real.exp (-base.S 206) → k.Beat f

/-- Canceling input. -/
structure Spray (beginI : 𝓡) (h : Line) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  tone : Tone beginI tailI h d d
  support : Function.support h ⊆ Icc beginI tailI
  zero : TestsZero beginI tailI h

open scoped Classical in
/-- Rent in a clean estimate. -/
def rent (t : 𝓡) (d : ℝ) : ℝ :=
  (if Active t then peak 0.60 else (cost 598)⁻¹) * d

/-- Moving average uses only the past (lag 1 to 2 in averaging units). -/
def lag (t s : 𝓡) : 𝓡 := (t - s) / gap 604

def weight (t s : 𝓡) : 𝓡 :=
  dirDerivWithin univ (1 : 𝓡) cstep (lag t s - 1) / gap 604

def lp (h : Line) (t : 𝓡) : Jet :=
  intervalIntegral start finish (fun s => weight t s • HarmonicTransfer.Slot.down s (h s))

/-- Sharper LP estimate in cavity. -/
structure QuietLP (h : Line) (d : ℝ) : Prop where
  reg : Regular (lp h)
  sup : ∀ t ∈ cavity, ‖lp h t‖ ≤ ‖HarmonicTransfer.Nscl‖⁻¹ * d
  primitive : ∀ a ∈ cavity, ∀ b ∈ cavity,
    ‖intervalIntegral a b (fun t => lp h t - HarmonicTransfer.Slot.down t (h t))‖ ≤ (cost 600)⁻¹ * d

end

/-! ## Output bills

In the prepared-response formulation at the cleared-motion
desk (see `Response`). Challenges pertain to different kinds of
incidents and to different watches. Each carries its own bill to be
met. Additionally we always ask for whole-velocity and exterior bounds.
-/

abbrev Places := Tx → AsymptoticVector3

def region (r : Desk) (Y : Places) (t : 𝓡) : Set AsymptoticVector3 :=
  (fun x => Y (t, x)) '' r.W

/-- General test. -/
structure Shelter (r : Desk) (Y : Places) (p : Post) (d : ℝ) : Prop where
  bound : ∀ t ∈ r.span, ∀ y ∈ region r Y t, ‖p.inc (t, y)‖ ≤ d
  div : ∀ t ∈ r.span, ∀ y ∈ region r Y t,
    cdiv univ (fun z => p.inc (t, z)) y = 0
  curl : ∀ t ∈ r.span, ∀ y ∈ region r Y t,
    ccurl univ (fun z => p.inc (t, z)) y = 0

theorem shelter_zero (D : Desk) (Y : Places) {p : Post} (e : p.inc = 0) :
    Shelter D Y p 0 := by
  constructor <;> rw [e] <;> simp

def Exterior (r : Desk) (Y : Places) (p : Post) (d : ℝ) : Prop :=
  ∀ t ∈ r.span, ∀ y ∉ region r Y t, ‖p.out (t, y)‖ ≤ d

/-- The two versions of the pressure estimate:
* through `finish`, with the `beginI` time (t_b) used for canceling inputs;
* to the end of the early handoff interval, with a given weight g. -/
inductive Version
  | full (parcel : Path) (beginI : 𝓡)
  | early (g : 𝓡 → ℝ)

/-- Profiles relevant for billing. -/
class Clock where
  parcel : Path
  beginI : 𝓡
  weight : 𝓡 → ℝ

variable [Params]

def Sends (r : Desk) (Y : Places) (p : Post) (h j : Line) : Prop :=
  ∀ t ∈ r.span, ∀ y ∈ region r Y t,
    p.inc (t, y) =
      if t < start then 0 else
        HarmonicTransfer.Slot.regField (h t) y + HarmonicTransfer.Slot.singFieldR t (j t) y

def inward (p : Post) (t : 𝓡) : Jet := Repinning.receive t (fun y => p.out (t, y))
def outward (p : Post) (t : 𝓡) : Jet := Repinning.send (fun y => p.out (t, y))

structure CleanBill (r : Desk) (p : Post) (β h : Line) (d m extra : ℝ) : Prop where
  toward : ∀ t ∈ cavity,
    ‖inward p t - β t + lp h t‖ ≤ rent t d ⊔ extra
  away : ∀ t ∈ r.span,
    ‖outward p t‖ ≤ cost 552 * m ⊔ rent t d ⊔ extra
  lowpass : QuietLP h d

structure SprayBill (r : Desk) (p : Post) (d extra : ℝ) : Prop where
  toward : ∀ t ∈ cavity, ‖inward p t‖ ≤ (cost 598)⁻¹ * d ⊔ extra
  away : ∀ t ∈ r.span, ‖outward p t‖ ≤ cost 552 * d ⊔ extra

structure Weighted (g : 𝓡 → ℝ) (r : Desk) (Y : Places) (p : Post) (d : ℝ)
    (w : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn w r.span
  nonneg : ∀ t ∈ r.span, 0 ≤ w t
  major : ∀ t ∈ r.span, ∀ y ∈ region r Y t,
    g t * ‖p.inc (t, y)‖ ≤ ‖w t‖
  mass : ‖intervalIntegral r.start r.stop w‖ ≤ d

def WeightBill (r : Desk) (p : Post) (g : 𝓡 → ℝ) (d extra : ℝ) : Prop :=
  ∀ t ∈ r.span, g t * ‖outward p t‖ ≤ cost 552 * d ⊔ extra

/-- Challenges on the incident. The last index is the bill (a predicate
on the extra error we're prepared to tolerate). For feedback into RR,
there will be a separate call to the cap with early version, which
doesn't price the actuator strength in the input, but can have
additional small error through activation.

In the full version we separately require a price on the actuator β that
the law is serving (see `Caps`). -/
inductive Challenge (r : Desk) (Y : Places) (p : Post) (d : ℝ) :
    Version → Line → (ℝ → Prop) → Prop
  | general {k β} (s : Shelter r Y p d) :
      Challenge r Y p d k β (fun _ => True)
  | clean {q b β h j m} (ok : Clean q h j β d m) (s : Sends r Y p h j) :
      Challenge r Y p d (.full q b) β (CleanBill r p β h d m)
  | spray {q b h} (ok : Spray b h d)
      (s : ∀ t ∈ r.span, ∀ y ∈ region r Y t,
        p.inc (t, y) = HarmonicTransfer.Slot.regField (h t) y) :
      Challenge r Y p d (.full q b) 0 (SprayBill r p d)
  | wash {g β w} (s : Shelter r Y p (peak 0.66 * d))
      (hw : Weighted g r Y p d w) :
      Challenge r Y p d (.early g) β (WeightBill r p g d)

/-- Cap theorem for a given law, at a given nonnegative input size d.

In use: for full-length, invoke with `Play β d`; for early,
`β` is ignored by the challenges and we don't require a price on β.
The resulting inequalities still hold on increasing the error `extra`. -/
def Caps (r : Desk) (Y : Places) (k : Version) (β : Line) (d : ℝ)
    (law : StressLaw) : Prop :=
  ∀ ⦃p u b Want err extra⦄, Response r b Y law p u →
    Challenge r Y p d k β Want →
    0 ≤ err → r.Le (u.error r Y) err → cost 813 * err ≤ extra →
    r.Le u.v (cost 813 * d ⊔ extra) ∧
      Exterior r Y p (cost 813 * d ⊔ extra) ∧ Want extra

/-! ## The prepared laws -/

/-- Stress law for the full-cap game.
Typically obtained in two stages: pressure law fixes
a notion of drive; then the KH actuator seeds and realizes it.
The early call doesn't need a choice of law: it uses zero stress.
-/
class Panelist where
  native : Line → StressLaw
  /-- The actuator potentiometer ($δψ$). -/
  knob : Line → (AsymptoticVector3 × Ang → 𝓡)

def unstressed (r : Desk) : StressLaw :=
  fun _ s => EqOn s 0 r.zone

section
open Panelist
variable [Panelist]

def pulse (β : Line) : Pt → AsymptoticVector3 :=
  fun z => knob β z.2 • asymptoticUnitVec 2

def dial (β : Line) (d : ℝ) : Call where
  law := native β
  pulse := pulse β
  price := cost 813 * d

/-- The actuator depends nearly-internally and linearly on the input. -/
class KnobLaw : Prop where
  add {β γ : Line} : NearlyInternal β → NearlyInternal γ → knob (β + γ) = knob β + knob γ
  smul (c : 𝓡) {β} : NearlyInternal β → knob (c • β) = c • knob β
  ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {β : X → Line} :
    NearlyInternal (Function.uncurry β) → NearlyInternal (Function.uncurry (knob ∘ β))

variable [KnobLaw]

theorem knob_zero : knob 0 = 0 := by simpa using KnobLaw.smul 0 (β := 0) (.const _)

theorem pulse_zero : pulse 0 = 0 := by
  funext z
  simp [pulse, knob_zero]

end

open Helm Clock Panelist

variable [Clock] [Panelist] [Helm]

abbrev across : Desk := deck.toDesk
abbrev skim : Desk := (deck.skim tailI).toDesk
abbrev here : Places := ship.CY
abbrev full : Version := .full parcel beginI

/-- Cleared responses on the virtual desk. -/
class CapsLaw : Prop where
  full {β d} : Play β d → Caps across here full β d (native β)
  short {d} : 0 ≤ d → Caps skim here (.early Clock.weight) 0 d (unstressed skim)

/-! ## Calling pressure for a rough leaf

We want all the challenge bills (including an exterior bound) even
on rough candidates for the leaf. Always take the leaf on the full
watch; the pressure call may instead be on the short watch. `ε` is
a possible extra activation cost on that watch (when pulse is
nonzero).
-/

open Filter

def Campaign (r : Desk) (k : Version) (β : Line) (d : ℝ)
    (pulse : Pt → AsymptoticVector3) (ε : ℝ) : Prop :=
  ∀ᶠ b in atTop, ∀ᶠ h in atTop, ∀ ⦃p l δ Want⦄,
    Candidate deck b h p l → 0 ≤ δ → deck.Costs (l.defect deck pulse) δ →
    Challenge r here p d k β Want →
      ∀ extra : ℝ, (cost 814)⁻¹ * d ⊔ cost 879 * δ ⊔ cost 879 * ε ≤ extra →
        Exterior r here p (cost 813 * d ⊔ extra) ∧ Want extra

/-- After passage through the leaf. -/
class Rated : Prop where
  blank {d} : 0 ≤ d → Campaign across full 0 d 0 0
  call {β d} : Play β d → Campaign across full β d (pulse β) 0
  wash {d} : 0 ≤ d → Campaign skim (.early Clock.weight) 0 d 0 0
  quiet {β} : Play β (cost 548) →
    Campaign skim (.early Clock.weight) 0 0 (pulse β) (cost 899)⁻¹

end PressureFeedback.LocalProgram

end

end OAI.MathematicalPhysics.NavierStokes
