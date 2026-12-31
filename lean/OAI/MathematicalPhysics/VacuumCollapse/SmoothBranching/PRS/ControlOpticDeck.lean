module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasTheater
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Job.StageJob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trig

/-!
# Fields for exterior laser expansions

See PRS III; we work on the punctured Cartesian cylinder in physical
coordinates, at points away from the foci (or sometimes on the whole
cylinder). This is for the WKB histories, before and during expansion
to finite but arbitrarily high order. See also `Optic.Film`.

* `Cue`, `Ask`: the nonlinear or linear problem and its settings.
* `Site.exterior`, `Site.aperture`, `Site.young`: where we work; where
  we need eikonals; where we demand accurate oscillatory expansions.
* `Wide`, `Slow`, `Tape`, `Phase`: fields satisfying twist/regularity/size
  and various support conditions.
* `Wave`: oscillatory fields. Decay along rays allows ignoring errors
  there at large ages in the oscillatory part; the mean equation gets a
  contribution even from the tails.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Cyl Ultra Stab.Laser
open Set
open scoped Topology

namespace Site

variable (s : Site)

/-- The exterior, in Cartesian coordinates. -/
def exterior : Set (V 4) :=
  {x | ∃ b, x ∈ putAt b '' s.way.exterior b}

/-- A window on the exterior: close in label, bounded in age. -/
def window (d : ℝ) (age : UnitID → ℝ) : Set (V 4) :=
  {x ∈ s.exterior | ∃ b y i l, s.way.On b i l y ∧ putAt b y = x ∧
    s.way.size i l < d ∧ i.age (y 0) < age i}

def aperture : Set (V 4) := s.window 10 (fun i => 2 * s.H i + 2)
def young : Set (V 4) := s.window 10 s.H

def surround : Set (V 4) := s.window 12 (fun i => 3 * s.H i)

/-- Window supporting amplitudes, at any standard (positive) width. -/
def beam (d : ℝ) : Set (V 4) := s.window d (fun i => 1.5 * s.H i)

def bias (z : ℂ) : ℝ := Real.log ‖z‖ / s.period
def weight (z : ℂ) (x : V 4) : ℝ := Real.exp (s.bias z * ell x)

end Site

namespace Control.Optic

/-- Fix either chamber chart to read a formula at a point. -/
def chart (x : V 4) : Bool := Classical.epsilon (fun b => x ∈ zone b 0.125)

/-- Read a formula in chamber coordinates. -/
def project {E : Type*} (f : Bool → V 4 → E) (x : V 4) : E :=
  f (chart x) (getAt (chart x) x)

end Control.Optic
open Control.Optic

namespace Site

variable (s : Site)

open Classical in
/-- Cut-off background phase, retaining the full phase on `surround`. -/
def carrier : V 4 → ℝ :=
  project fun b y =>
    let i := s.way.index b y
    if y ∈ s.way.lanes b then
      Real.smoothTransition (14 - s.way.size i (s.way.label b y)) *
      Real.smoothTransition (4 - i.age (y 0) / s.H i) * s.way.phase b y
    else 0

end Site

namespace Control.Optic

/-- Two real channels. -/
abbrev Duo (E : Type*) := Bool → E

structure Cue where
  linear : Bool
  pin : Bool
  side : Bool

namespace Cue

variable (c : Cue)

/-- Support constraint for the pinned problem only. -/
def shape : Set (V 4) := if c.pin then zone c.side 0.12 else univ

def size : ℝ := if c.linear && !c.pin then 0.13 else 0.125

/-- Seam for the gauge constraint or incoming data. -/
def brim : Set (V 4) := putAt c.side '' {y | rad (sp y) = c.size}

/-- Home packets through which we require an interior solution. -/
def uses (s : Site) : UnitID → Prop :=
  if c.pin then fun i => s.home i ∧ i.origin = c.side else s.home

end Cue

inductive Ask
  | run
  | reply (j : Job)

namespace Ask

def cue : Ask → Cue
  | run => ⟨false, false, false⟩
  | reply j => ⟨true, j.pin, j.side⟩

abbrev linear (r : Ask) := r.cue.linear
abbrev pin (r : Ask) := r.cue.pin
abbrev side (r : Ask) := r.cue.side

def z : Ask → Hy ℂ
  | run => 1
  | reply j => j.z

end Ask

variable {E : Type*}

/-- Multiply the complex pair by z. (`false`: real; `true`: imaginary.) -/
def rotate [AddCommGroup E] [Module ℝ E] (z : ℂ) (f : Duo E) (b : Bool) : E :=
  (Replay.probe b * z).re • f false - (Replay.probe b * z).im • f true

def Twist [AddCommGroup E] [Module ℝ E]
    (s : Site) (z : ℂ) (Ω : Set (V 4)) (f : Duo (V 4 → E)) : Prop :=
  ∀ x ∈ Ω, ∀ b, f b (dy s.ticks x) = rotate z (fun c => f c x) b

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (w : Theater) (r : Ask)

/-- Cylindrical jet bounds; in particular, smooth at x. -/
abbrev CJ (B : Budget) (A : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) : Prop :=
  SmoothJetAt B A (fun y => f (rad x • y)) (dir x)

abbrev CJfast (B : Budget) (A : Hy ℝ) (f : Hy (V 4 × ℝ → E))
    (x : Hy (V 4)) (θ : Hy ℝ) : Prop :=
  SmoothJetAt B A (fun y => f (rad x • y.1, y.2)) (dir x, θ)

def Price (Ω : Hy (Set (V 4))) (A : Hy ℝ) (f : Hy (Duo (V 4 → E))) : Prop :=
  ∀ b : Bool, ∀ x : Hy (V 4), Ev (x ∈ Ω) →
    CJ w.scale.sub (A * w.site.weight r.z x) (f b) x

def PriceFast (Ω : Hy (Set (V 4))) (A : Hy ℝ) (f : Hy (Duo (V 4 × ℝ → E))) : Prop :=
  ∀ b : Bool, ∀ (x : Hy (V 4)) (θ : Hy ℝ), Ev (x ∈ Ω) →
    CJfast w.scale.sub (A * w.site.weight r.z x) (f b) x θ

structure Sound (Ω : Hy (Set (V 4))) (f : Hy (Duo (V 4 → E))) : Prop where
  twist : Ev (Twist w.site r.z Ω f)
  support : Ev (∀ x ∈ Ω, x ∉ r.cue.shape → ∀ b, f b x = 0)
  jets (b : Bool) (x : Hy (V 4)) :
    Ev (x ∈ Ω) → CJ w.scale.sub (w.site.weight r.z x) (f b) x

structure Wide (f : Hy (Duo (V 4 → E))) : Prop extends Sound w r Cyl.X f where
  puncture : Ev (∀ b, f b 0 = 0)

abbrev Slow (f : Hy (Duo (V 4 → E))) : Prop :=
  Sound w r w.site.exterior f

structure Tape (f : Hy (Duo (V 4 → E))) : Prop extends Wide w r f where
  quiet : Ev (∀ x ∈ w.settle.reserve r.pin, ∀ b, f b x = 0)

/-- Negligible on the punctured space. -/
def Faint (f : Hy (Duo (V 4 → E))) : Prop :=
  ∀ n : ℕ, Price w r Cyl.X (w.scale.a ^ n) f

structure Phase (f : Hy (Duo (V 4 → ℝ))) : Prop extends Sound w r w.site.exterior f where
  lane : Ev (∀ x ∈ w.site.exterior, x ∉ w.site.surround → ∀ b, f b x = 0)

structure SoundFast (Ω : Hy (Set (V 4))) (f : Hy (Duo (V 4 × ℝ → E))) : Prop where
  twist : Ev (∀ θ, Twist w.site r.z Ω (fun b x => f b (x, θ)))
  support : Ev (∀ x ∈ Ω, x ∉ r.cue.shape → ∀ b θ, f b (x, θ) = 0)
  jets (b : Bool) (x : Hy (V 4)) (θ : Hy ℝ) :
    Ev (x ∈ Ω) → CJfast w.scale.sub (w.site.weight r.z x) (f b) x θ

def fading (age : ℝ) : ℝ := Real.exp (-0.8 * age)

structure Roll (f : Hy (Duo (V 4 × ℝ → E))) : Prop
    extends SoundFast w r w.site.exterior f where
  lane (d : ℝ) : 0 < d →
    Ev (∀ x ∈ w.site.exterior, x ∉ w.site.beam d →
      ∀ᶠ y in 𝓝 x, ∀ b θ, f b (y, θ) = 0)
  decay (b c : Bool) (i : Hy UnitID) (y : Hy (V 4)) (θ : Hy ℝ) :
    Ev (putAt c y ∈ w.site.exterior ∧ ∃ l, w.site.way.On c i l y) →
    CJfast w.scale.sub (w.site.weight r.z (putAt c y) * fading (i.age (y 0)))
      (f b) (putAt c y) θ

structure Wave (n : ℕ) (f : Hy (Duo (V 4 × ℝ → E))) : Prop extends Roll w r f where
  music : ∃ m : ℕ, Ev (∀ x ∈ w.site.exterior, ∀ b, Musical m n (fun θ => f b (x, θ)))

end Control.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
