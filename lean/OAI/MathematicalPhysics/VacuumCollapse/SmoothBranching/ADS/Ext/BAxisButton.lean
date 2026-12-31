module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSlotBadge

/-!
# Operating the ruling oscillator

Given pulses on the wings, play the ruling oscillator: an operation on
spacetime fields. With a pulse choice for each clock frequency this
gives a multiplier (`Horn`).

We describe the part of spacetime of interest as a **box**, the set
of points reached with certain launch and aperture conditions. Important
behaviors are to preserve box support, and reduce to formulas with
no branch sums at all in the box. We specify a law for the operations,
including formulas relating them to window inversion.

This file has data and specifications; conditions for obtaining all
the results are given separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL ZoomCalc Raw

variable [Zoom]

namespace Stave

/-- A launch cutoff for a stave (not an amplitude, just a predicate). -/
abbrev Cut := Bool → K → Launch K → Prop

variable (s : Stave K)

/-- Through the face of a wing, on a specified tile shift.
We work modulo integer offsets. -/
def Through (clk : K) (e : Bool) (z : K) (a : Coord K) : Prop :=
  s.Face e z a ∧ IntK (clk - Wing.sign e * (z - (s.wing e).theta a.1))

/-- Part of a wing in use. -/
def Allows (clk : K) (cut : Cut) (e : Bool) (z : K) (a : Coord K) : Prop :=
  s.Through clk e z a ∧ cut e z a.1

/-- Points reached. -/
def box (clk : K) (cut : Cut) : Set K4 :=
  {x | ∃ e z a, s.Allows clk cut e z a ∧ x = (s.wing e).hit z a}

def Saturated (clk : K) (cut : Cut) : Prop :=
  ∀ e z a, s.Through clk e z a →
    (s.wing e).hit z a ∈ s.box clk cut → cut e z a.1

/-- Evaluate wing data in spacetime by the branches of the chart.
Includes marker on the pad but not other markers (the data should
include those). -/
def sound {B : Type} [AddCommMonoid B] [Module KC B] (clk : K)
    (u : Bool → K → Coord K → B) (x : K4) : B :=
  ∑ e : Bool,
    let w := s.wing e
    flare 2 (w.chart.pad x) •
      ∑ j : Branch,
        let a := w.chart.back j x
        let z := w.read e clk a
        (w.chart.share j x : KC) • u e z (w.leave z a)

end Stave

namespace Axis

/-- Equipment for one ruling oscillator. -/
structure Button where
  stave : Stave K
  clk : K
  pulse : Bool → K → Coord K → Pulse KC

namespace Button

variable (b : Button)

/-- Ruling segment data at a launch. -/
def segment (e : Bool) (z : K) (l : Launch K) : Window.Segment where
  wing := b.stave.wing e
  l := l
  pulse t := b.pulse e z (l, t)
  pos t := (b.stave.wing e).hit z (l, t)

/-- Operation in spacetime. -/
def op (o : Use) (y : MF) : MF :=
  b.stave.sound b.clk (fun e z a =>
    (b.stave.taper e z a : KC) • (b.segment e z a.1).eval o y a.2)

/-- Frequency multiplier. -/
def horn {i : Type} (btn : Clock i → Button) : Horn i where
  C k := (btn k).op .C
  T k := (btn k).op .T

/-- Linearity condition. -/
def Linear : Prop := ∀ e z a, (b.pulse e z a).Linear

/-- Pulse data are liftable on a parameter set. -/
structure PulseLiftsOn {X R : Type} [Reps X R] (S : Set X) (btn : X → Button) : Prop where
  point (e o) : LiftsOn
    (fun v : X × K × Coord K × KM => ((btn v.1).pulse e v.2.1 v.2.2.1).point o v.2.2.2)
    (Prod.fst ⁻¹' S)
  send (e o) : LiftsOn
    (fun v : X × K × Coord K × KM => ((btn v.1).pulse e v.2.1 v.2.2.1).send o v.2.2.2)
    (Prod.fst ⁻¹' S)
  emit (e) : LiftsOn
    (fun v : X × K × Coord K × SW.Lane KC => ((btn v.1).pulse e v.2.1 v.2.2.1).emit v.2.2.2)
    (Prod.fst ⁻¹' S)

/-- Deck and support conditions used with a launch cut. -/
structure On (cut : Stave.Cut) : Prop where
  saturated : b.stave.Saturated b.clk cut
  deck : ∀ e z a, b.stave.Allows b.clk cut e z a →
    ∀ z' a', b.stave.Allows b.clk cut e z' a' →
    (b.stave.wing e).hit z a = (b.stave.wing e).hit z' a' →
    b.pulse e z a = b.pulse e z' a'

/-- Local pulse criterion, no emission at the root.
Only matches pointwise part (we'll use a reference with zero emitter). -/
def Local (cut : Stave.Cut) (w : Window) (x : K4) (p : Pulse KC) : Prop :=
  ∃ e z a, b.stave.Allows b.clk cut e z a ∧
    w.chart x = (b.stave.wing e).hit z a ∧
    w.taper x = (b.stave.wing e).fringe a ∧
    (b.pulse e z a).point = p.point ∧
    (b.pulse e z a).emit = 0

/-- Placement criterion for window inversion. -/
structure Plays (cut : Stave.Cut) (w : Window) : Prop where
  virtual : w.secular = false →
    ∀ x ∈ w.S, b.Local cut w x (w.pixel x).virtual
  plugged : w.secular = true →
    ∀ x ∈ w.S, w.rail x = none → b.Local cut w x ((w.pixel x).plugged (w.socket x))
  along : w.secular = true →
    ∀ x ∈ w.S, ∀ r, w.rail x = some r →
    ∃ e z l,
      (∀ t ∈ r.domain, b.stave.Allows b.clk cut e z (l, t)) ∧
      (∀ t ∈ r.domain, w.chart (r.curve t) = (b.stave.wing e).hit z (l, t)) ∧
      (∀ t ∈ r.domain, w.taper (r.curve t) = (b.stave.wing e).fringe (l, t)) ∧
      (b.stave.wing e).Lined l r ∧
      ∃ q : KC, q ≠ 0 ∧ ∀ t ∈ r.domain, b.pulse e z (l, t) = w.toned (r.curve t) q

/-- Behavior of the ruling oscillator. These properties are used
many times:
* the support criterion and formula reducing the response to any one
  ruling representation;
* this also means we obtain window inversion formulas under the
  placement criterion;
* locality along passes.
-/
structure Law : Prop where
  linear (o) : IsLinearMap KC (b.op o)
  lifts : ∀ {y}, Lifts y → ∀ o, Lifts (b.op o y)
  send (e z l o) : ∀ {y : MF}, Lifts y →
    Lifts (fun t => (b.pulse e z (l, t)).send o (y ((b.stave.wing e).hit z (l, t))))
  support : ∀ {cut}, b.stave.Saturated b.clk cut →
    ∀ {y}, (∀ x, x ∉ b.stave.box b.clk cut → y x = 0) →
    ∀ o x, x ∉ b.stave.box b.clk cut → b.op o y x = 0
  formula : ∀ {cut}, b.On cut →
    ∀ {e z a}, b.stave.Allows b.clk cut e z a →
    ∀ {y}, Lifts y → ∀ o,
    b.op o y ((b.stave.wing e).hit z a) =
      ((b.stave.wing e).fringe a : KC) • (b.segment e z a.1).eval o y a.2
  answers : ∀ {cut}, b.On cut → ∀ {w : Window}, w.Good → b.Plays cut w →
    ∀ {y f}, Lifts y → Lifts f → w.Answers y f (b.op .C y - b.op .T f)
  locality : ∀ {cut}, b.On cut →
    ∀ {e z a}, b.stave.Allows b.clk cut e z a →
    ∀ {y y'}, Lifts y → Lifts y' →
    (∀ t, (b.stave.wing e).Pass a.1 a.2 t →
      y ((b.stave.wing e).hit z (a.1, t)) = y' ((b.stave.wing e).hit z (a.1, t))) →
    ∀ o, b.op o y ((b.stave.wing e).hit z a) = b.op o y' ((b.stave.wing e).hit z a)

/-- Additionally for a frequency family. -/
structure Works {i : Type} [Finite i] (btn : Clock i → Button) : Prop where
  law : ∀ k, CartInt k → (btn k).Law
  C : (horn btn).C.Good
  T : (horn btn).T.Good

end Button
end Axis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
