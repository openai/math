module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentDefs

/-!
# Narrow: exact robustness using selected prices and contexts

We can restrict robustness to testing price in a class of scalar contexts.
Its only required closure property is that these contexts survive legal
stock/oscillator extensions by finite programs (durable powers requests
and records).

This is useful in particular for testing just literal book-price
surroundings of a given sheet. The surrounding may include mandatory
requests and background data. See also Catalogue.

We allow components with arbitrary stock as starting points, but
purchases actually used in the narrow theory will be by finite programs.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L M : Type}


variable (c : LocalScene p N)

/-- The new stock comes from appending a program in the new oscillator kit.
Doesn't include goodness or oscillator extension. -/
def Append (K J : Kit c.s p N L) : Prop :=
  ∃ S, Program c J S ∧ J.stock = K.stock ∪ S

/-- Class of surroundings to test in a given scene.
Its arguments are a pullback to a (possibly different) finite label
space, background, already installed kit at those labels (including
old stock), and stamp of one-off tasks on it. We only test legal
surroundings. -/
structure Policy (L : Type) where
  allows {M : Type} [Finite M] (g : M → L) (bg : Probe c.D.data M)
    (H : Kit c.s p N M) (T : Stamp c.s p N M) : Prop
  closed {M : Type} [Finite M] {g bg} {H J : Kit c.s p N M} {T : Stamp c.s p N M} :
    H.Good → T.Legal H.osc → H.Sub J → J.Good → Append c H J →
      allows g bg H T → allows g bg J T

/-- Test surroundings as above, with also a renaming.
Stock to be tested lands here, through relabeling and renaming.
Pins (`B` below) specify oscillator names to keep fixed,
e.g., pinning every variable of a given starting kit. -/
structure Desk (L : Type) where
  M : Type
  [fin : Finite M]
  g : M → L
  e : Equiv.Perm Var
  bg : Probe c.D.data M
  H : Kit c.s p N M
  T : Stamp c.s p N M

attribute [instance] Desk.fin

def Pins (B : Set Var) (e : Equiv.Perm Var) : Prop :=
  ∀ v ∈ B, e v = v

variable {c}

namespace Desk

variable (d : Desk c L)

def base : Probe c.D.data d.M := total c d.bg d.H d.T

def image (K : Kit c.s p N L) : Kit c.s p N d.M :=
  (K.rename d.e).pull d.g

/-- A legal test of a kit with specified pins, in an allowed context. -/
structure Tests (P : Policy c L) (B : Set Var) (K : Kit c.s p N L) : Prop where
  pins : Pins B d.e
  allows : P.allows d.g d.bg d.H d.T
  good : d.H.Good
  legal : d.T.Legal d.H.osc
  sub : (d.image K).Sub d.H

/-- Extension from K to J introduces no name in conflict. -/
def Open (K J : Kit c.s p N L) : Prop :=
  (d.image K).Apart d.H (d.image J)

/-- Append another kit (by union, typically along an included kit). -/
abbrev after (J : Kit c.s p N L) : Desk c L := {d with H := d.H.union (d.image J)}

/-- Multiply into the background instead. -/
def payment [Finite L] (x : Probe c.D.data L) : EReal :=
  (d.base * x.pull d.g).price

end Desk

/-- Extension within robust price bounds, using narrow contexts only.
Price includes stock usage before/after. -/
structure Band (P : Policy c L) (B : Set Var) (K J : Kit c.s p N L) (a b : ℝ) : Prop where
  source : K.Good
  target : J.Good
  sub : K.Sub J
  append : Append c K J
  bounds {d : Desk c L} : d.Tests P B K → d.Open K J →
    d.base.price + (a : EReal) ≤ (d.after J).base.price ∧
    (d.after J).base.price ≤ d.base.price + (b : EReal)

/-- Adding a basket safely within a robust upper bound.
The lower bound comes free. -/
def Buy (P : Policy c L) (B : Set Var) (K : Kit c.s p N L)
    (S : Set (Offer c.s p N L)) (b : ℝ) : Prop :=
  Band P B K (K.add S) 0 b

/-- Cost bound on purchasing a passive measurement. -/
def Fund [Finite L] (P : Policy c L) (B : Set Var) (K : Kit c.s p N L)
    (x : Probe c.D.data L) (b : ℝ) : Prop :=
  ∀ d : Desk c L, d.Tests P B K → d.payment x ≤ d.base.price + (b : EReal)

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
