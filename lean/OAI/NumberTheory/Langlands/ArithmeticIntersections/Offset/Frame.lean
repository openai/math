module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs

/-!
# Two-place offset frames
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

open Filter

/-- Offset frame for two places. Given bundles at large offsets, aim to
construct a bundle recovered by a Koszul square from large offsets. -/
structure Frame (R : Arith) where
  /-- Bundles at large offsets. -/
  U : ℝ → R.Bundle
  /-- Transitions for each of two places. -/
  step (i : Bool) (a b : ℝ) : Mor (U b).obj (U a).obj
  /-- Would-be bundle at zero. -/
  V : R.Bundle
  /-- Arrows from large offsets to zero. -/
  leg (i : Bool) (a : ℝ) : Mor (U a).obj V.obj

namespace Frame

variable (X Y : Frame R)

/-- Legs compatible along each place; legs forming Koszul squares. -/
structure Fits : Prop where
  same : ∀ᶠ a in atTop, ∀ b, a ≤ b → ∀ i,
    X.step i a b ≫ₐ X.leg i a = X.leg i b
  swap : ∀ᶠ a in atTop,
    X.step false a (a+a) ≫ₐ X.leg true a =
      X.step true a (a+a) ≫ₐ X.leg false a

structure Good (v : Bool → R.Place) : Prop extends X.Fits where
  cp : (v false).Coprime (v true)
  step : ∀ᶠ a in atTop, ∀ i, (v i).Sharp (X.step i a (a+a))
  leg : ∀ᶠ a in atTop, ∀ i, (v i).Sharp (X.leg i a)

abbrev Fam := ∀ a, Mor (X.U a).obj (Y.U a).obj

/-- Naturality on a tail. -/
def Natural (f : X.Fam Y) : Prop :=
  ∀ᶠ a in atTop, ∀ b, a ≤ b → ∀ i,
    X.step i a b ≫ₐ f a = f b ≫ₐ Y.step i a b

/-- Descent to offset zero. -/
def Maps (f : X.Fam Y) (g : Mor X.V.obj Y.V.obj) : Prop :=
  ∀ᶠ a in atTop, ∀ i, X.leg i a ≫ₐ g = f a ≫ₐ Y.leg i a

@[irreducible] noncomputable def descend (f : X.Fam Y) : Mor X.V.obj Y.V.obj :=
  open Classical in if h : ∃ g, X.Maps Y f g then h.choose else 0

theorem maps_descend {f : X.Fam Y} (h : ∃ g, X.Maps Y f g) :
    X.Maps Y f (X.descend Y f) := by
  rw [descend, dite_eq_left h]
  exact h.choose_spec

end Frame

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
