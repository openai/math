module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Invariant cuts on emitter tape slots

Families invariant under the generic radix action. Also transport from a tail.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open Filter

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

abbrev CutFam (t : ETape P L) (B : Box L) :=
  ∀ w, (t.S B w).Cut

namespace CutFam

variable {t : ETape P L} {B : Box L} (c : t.CutFam B)

/-- Invariant under slot radices. -/
def Invariant : Prop :=
  ∀ (p) ⦃u w⦄, u ≤ w → (t.radSG p B u w).push (c w) = c u

/-- Invariant on a tail. -/
def InvariantTail : Prop :=
  ∀ᶠ u in atTop, ∀ (p) ⦃w⦄, u ≤ w → (t.radSG p B u w).push (c w) = c u

def Rational : Prop :=
  ∀ w, (t.S B w).Rational (c w)

/-- Invariant family agreeing on a tail (if it exists). -/
def transport : t.CutFam B :=
  open Classical in
  if h : ∃ d : t.CutFam B, d.Invariant ∧ ∀ᶠ w in atTop, d w = c w
  then h.choose else fun _ => ⊥

end CutFam

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
