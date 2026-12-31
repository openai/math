module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Stencil.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Rotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Ingot

/-!
# Wage: interface to the compact transmission theorem

An interface for ADS `dann` in F.D5,D8. See `Fabric` for spaces (active
variables, passive arguments, and parameters); `Stencil.Core` for the
form of the model operator.

* `Stall`: a test family of placements on active cloths (square or
  loom), with actual weights, germ data, cash units, and frequency
  assignments.
* `Stall.Ready`: positioning assumptions. These include elementary
  aperture geometry and separation; test success on pilots / placement
  and dilation; and family regularity (lifting and optional tag
  motions).
* `Wages`: solve the missing equations on all such cloths, and also the
  system with stress equations instead of four diagonal values, for the
  loom. We allow the *actual* maps instead of stencils as long as they are
  close. Hold the widths and support conditions fixed, paying a controlled
  price (the precision is chosen accordingly).

Only the single-slot theorem; handling layers, and the synthesis of
physical commands, is for later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Wage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra

open Place Place.Voltage Symbol Joint Stencil

variable [Request] [Design]

/-- Perturbation stencil with our polynomial variables. -/
abbrev Tailor (k : Kind) := Tail dims k (Minor.Knob dims k)

section Fees

variable [Forecast] [Zoom]

/-- Fee ceiling on width parameters and primitive coefficients
(the latter may have the additional factor order + 1 for germ data). -/
def fee (b : Book) := b.d / c 17

/-- Accuracy required for replacing the model operator by the actual. -/
def accuracy (b : Book) (H : ℕ) := (H : ℝ) / 2 * b.d

/-- Cost of inversion. -/
def loss (b : Book) (H : ℕ) := (H : ℝ) / 4 * b.d

end Fees

section Stalls

variable [Forecast] [Zoom]

structure Stall (b : Book) (k : Kind) (P : Type) where
  date : Date b.page
  τ : K
  germ : P → Touch.GermVar → K
  cash : P → K
  lines : P → Leg k → Line b.page
  chit : P → Chit b.page K

namespace Stall

variable {b : Book} {k : Kind} {P : Type} (s : Stall b k P)

def actual (p : P) : Strike k :=
  Tempest.actual b s.date (s.lines p) (s.chit p)

def ξ (p : P) : K := s.cash p * s.chit p (s.date, .cash)

def tempest [Ingot] (proj : Storm 2 → Tempest k 2) (p : P) : Tempest k 2 :=
  proj (Ingot.storm (s.germ p) (s.cash p))

def form [FrameTheory] (p : P) : Song.Form K := fun n =>
  Matrix.of (FrameTheory.copattern.specialize (s.germ p) n)

variable [Boards]

def stamp (p : P) : Stamp dims k (Minor.Knob dims k) where
  s := Minor.sample (s.actual p)
  zeta := s.τ ^ 13 * s.ξ p
  tau := s.τ
  values := Minor.setting (board dims k).fuel (s.germ p) s.τ (s.ξ p) (s.actual p)

def cost : Minor.Knob dims k → ℕ
  | .germ i => Minor.Rotor.order i + 1
  | _ => 1

variable [FrameTheory] [Ingot] [Touch.Battery] {P' : Type} [Reps P P']

structure Ready (proj : Storm 2 → Tempest k 2) (l : Layout dims k P) : Prop where
  pos : 0 < b.f
  tau : Price (b.d / 5) s.τ
  -- Steering
  valid (p) : Tempest.RequestOK b s.date (s.chit p)
  germ (p v) : Price (-((Minor.Rotor.order v : ℝ) + 1) * b.i 4) (s.germ p v)
  cash (p) : Price (-b.i 4) (s.cash p)
  pass (p) : ∀ t ∈ Touch.Battery.tests, Low (0.01 * b.d) (t.value (s.germ p) (s.ξ p))
  lit (p) : (s.tempest proj p).Lit b s.τ
  stable (p) : (s.tempest proj p).Stable b s.τ s.date (s.lines p) (s.form p) (s.cash p)
  fuel (p) : MvPolynomial.aeval (Minor.sample (s.actual p)) (board dims k).fuel ≠ 0
  -- Geometry
  spot : 0 ≤ l.widths.spot
  spot_x : l.widths.spot < l.widths.x
  pulse : l.widths.spot ≤ l.widths.pulse
  pulse_b : l.widths.pulse < l.widths.b
  xWidth : l.widths.x ≤ l.widths.b
  bWidth : l.widths.b ≤ fee b
  center (p) : Price 0 (l.center p)
  hit (p i) : (l.y i).fits p ((s.stamp p).intercept i (l.center p))
  x (p i) : Price 0 ((s.lines p i).vX)
  drift (p i) : Price (max (l.widths.pulse - l.widths.spot) (l.widths.b - l.widths.x))
    ((s.stamp p).drift i)
  sep (p i j) : i ≠ j → Low 0 ((s.lines p i).vX - (s.lines p j).vX)
  -- Families
  walk {p} : l.tests.walk p → p = fun _ => p 0
  tie {p p'} : l.tests.tie p p' → p = p'
  vary {p} : l.tests.plot p → ∀ i j,
    s.germ (p i) = s.germ (p j) ∧ s.cash (p i) = s.cash (p j) ∧
    s.lines (p i) = s.lines (p j) ∧
    (∀ k, tagAt s.date k = none → s.chit (p i) k = s.chit (p j) k)
  price (v p) : Price (-(cost v * fee b)) ((s.stamp p).values v)
  lifts (v) : Lifts (fun p => (s.stamp p).values v)
  slow (v) {p} : l.tests.plot p → l.tests.code.ok fun i => (s.stamp (p i)).values v

end Stall
end Stalls

set_option synthInstance.maxSize 256

section Operator

variable [Boards] [Forecast] [Zoom] {b : Book} {k : Kind} {P P' : Type} [Reps P P']
  (H : ℕ) (t : Tailor k) (s : Stall b k P) (l : Layout dims k P)

def Symm (f : Bulk P) : Prop :=
  ∀ i j, f i j = f j i

/-- An admissible map from span and debt to missing equations. -/
structure Missing (m : Span dims k P → Open dims k P → Open dims k P) : Prop where
  ok {w g} : l.SpanOK w → l.OpenOK g → l.OpenOK (m w g)
  add {w g w' g'} :
    l.SpanOK w → l.OpenOK g → l.SpanOK w' → l.OpenOK g' →
      m (w + w') (g + g') = m w g + m w' g'
  compare {w g q} :
    l.SpanOK w → l.OpenOK g → Price q w → Price q g →
    Price (q + accuracy b H) (m w g - t.mend s.stamp w g)

/-- An admissible stress map. -/
structure Stress (S : Span dims k P → Open dims k P → Bulk P → Bulk P) : Prop where
  ok {w g h} : l.SpanOK w → l.OpenOK g → l.BulkOK h →
    l.BulkOK (S w g h) ∧ Symm (S w g h)
  add {w g h w' g' h'} :
    l.SpanOK w → l.OpenOK g → l.BulkOK h →
    l.SpanOK w' → l.OpenOK g' → l.BulkOK h' →
    S (w + w') (g + g') (h + h') = S w g h + S w' g' h'
  compare {w g h q} :
    l.SpanOK w → l.OpenOK g → l.BulkOK h → Price q w → Price q g → Price q h →
    Price (q + accuracy b H) (S w g h - t.pay s.stamp w g h)

/-- Leftover cushions, for Bianchi recovery. -/
structure Pinned (R : Open dims k P) : Prop where
  price : ∃ q, Price q R
  where_ (i a b) : R i a b ≠ 0 → (∃ j, i = pin dims k j) ∧ a = 0 ∧ b = 0
  diag (q) (p : P) :
    (∀ i x, Price q (R i 0 0 p (x, ((s.stamp p).intercept i x.1, x.2)))) →
    ∀ i a b m, Price q (R i a b p m)

structure Solves : Prop where
  missing {m} : Missing H t s l m → ∀ q R, l.OpenOK R → Price q R →
    ∃ w g, m w g = R ∧
      l.SpanOK w ∧ l.OpenOK g ∧ Price (q - loss b H) w ∧ Price (q - loss b H) g
  stress : k = .loom →
    ∀ ⦃m S⦄, Missing H t s l m → Stress H t s l S →
      ∀ q F, l.BulkOK F → Price q F → Symm F →
        ∃ w g h, S w g h = F ∧ Pinned s (m w g) ∧
          l.SpanOK w ∧ l.OpenOK g ∧ l.BulkOK h ∧
          Price (q - loss b H) w ∧ Price (q - loss b H) g ∧ Price (q - loss b H) h

end Operator

/-- The compact transmission conclusion required of the chosen models. -/
def Wages [Boards] [FrameTheory] [Ingot] [Touch.Battery] {k : Kind}
    (proj : ∀ [Zoom], Storm 2 → Tempest k 2)
    (H : ℕ) (t : Tailor k) : Prop :=
  ∀ [Forecast] [Zoom] {b : Book} {P P' : Type} [Reps P P']
    (s : Stall b k P) (l : Layout dims k P),
    s.Ready proj l → Solves H t s l

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Wage
