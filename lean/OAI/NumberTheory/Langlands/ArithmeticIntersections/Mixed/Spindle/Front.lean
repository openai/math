module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Tail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.TwoPlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Complete

/-!
# Fronts to complete tails into slots
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open Offset Filter

variable {s : Spindle R}

/-- Sharpness and lower depth, required in the tail only. -/
structure TailSharp (s : Spindle R) (P : PrimePlaces R) : Prop where
  sharp (B p) : ∀ᶠ u in atTop, ∀ w, u ≤ w → (P.place p).Sharp (s.step B p u w)
  lower (B p) : ∀ᶠ u in atTop, ∀ w, u ≤ w →
    (P.place p).VanishesTo (s.step B p u w) (B.lowerDepth p (w-u))

noncomputable section

/-- Data of bundles at zero offset and legs. -/
structure Front (s : Spindle R) where
  S : Box 0.54 → ℝ → R.Bundle
  leg (B w) (i : Bool) (a : ℝ) : Mor (s.tail B (w+a)).obj (S B w).obj

@[instance_reducible] def frameT (s : Spindle R) (w : ℝ) : Frame R where
  U a := s.X (w+a)
  step i a b := s.radT (prime i) (w+a) (w+b)
  V := s.X w
  leg i a := s.radT (prime i) w (w+a)

namespace Front

variable (f : Front s)

@[instance_reducible] def fr (B : Box 0.54) (w : ℝ) : Frame R where
  U a := s.tail B (w+a)
  step i a b := s.step B (prime i) (w+a) (w+b)
  V := f.S B w
  leg := f.leg B w

@[instance_reducible] def out : Parts s where
  S := f.S
  ev B w := (f.fr B w).descend (s.frameT w) fun a => s.inTail B (w+a)
  res B C w := (f.fr C w).descend (f.fr B w) fun a => s.up B C (w+a)
  rad p B u w := (f.fr B w).descend (f.fr B u) fun a => s.step B p (u+a) (w+a)

/-- Frames sharp with correct degree. -/
structure Good (P : PrimePlaces R) (r : ℝ) : Prop where
  box : s.BoxValid P r
  places : P.Valid
  tail : s.TailSharp P
  frame (B w) : (f.fr B w).Good (Offset.places P)
  deg (B w) {v} : B.mass < v →
    R.deg (f.S B w).obj = R.deg (s.tail B v).obj - r * B.moment * (w-v)

end Front

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
