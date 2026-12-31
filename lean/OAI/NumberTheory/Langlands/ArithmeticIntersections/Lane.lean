module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Emitter lanes

Abstraction of an emitter slot (or a colored part of it) for crossing arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac
open Filter

variable {R : Arith}

/-- An emitter slot and its maps. -/
structure Lane (T : ℝ → R.C) where
  X : ℝ → R.C
  ev (w : ℝ) : Mor (X w) (T w)
  rad (p : Nat.Primes) (u w : ℝ) : Mor (X w) (X u)

namespace Lane

variable {T : ℝ → R.C}

/-- The maps commute, the slot is locally unchanged under a fixed auxiliary
radix `q`, and for sufficiently large width evaluation is a local injection. -/
structure Good (l : Lane T) (v : R.Place)
    (π : Nat.Primes → (u w : ℝ) → Mor (T w) (T u)) (q : Nat.Primes) : Prop where
  ev (p) {u w} : 0 ≤ u → u ≤ w →
    l.ev w ≫ₐ π p u w = l.rad p u w ≫ₐ l.ev u
  rad_self (p u) : l.rad p u u = aid _
  rad_trans (p) {u x w} : u ≤ x → x ≤ w →
    l.rad p x w ≫ₐ l.rad p u x = l.rad p u w
  rad_comm (p r) {u x x' w} :
    u ≤ x → u ≤ x' → x - u = w - x' →
    l.rad r x w ≫ₐ l.rad p u x = l.rad p x' w ≫ₐ l.rad r u x'

  iso {u w a b} : u ≤ w → a ≤ b → ((v.reduce a b).map (l.rad q u w)).IsIso
  broad {a b} : a ≤ b → ∀ᶠ w in atTop, ((v.reduce a b).map (l.ev w)).Monic

variable (l m : Lane T) (v : R.Place) (a b : ℝ)

/-- A family of crossing maps on a single window. -/
abbrev Family :=
  (w : ℝ) → Mor (v.reduce a b (l.X w)) (v.reduce a b (m.X w))

/-- Compatibility with evaluation and all radices. -/
structure Crosses (f : l.Family m v a b) : Prop where
  ev {w} : 0 ≤ w → f w ≫ₐ (v.reduce a b).map (m.ev w) = (v.reduce a b).map (l.ev w)
  rad (p) {u w} : u ≤ w →
    f w ≫ₐ (v.reduce a b).map (m.rad p u w) = (v.reduce a b).map (l.rad p u w) ≫ₐ f u

def Sends : Prop := ∃ f, l.Crosses m v a b f

open Classical in
/-- Chosen crossing maps if they exist. -/
def cross : l.Family m v a b :=
  if h : l.Sends m v a b then h.choose else fun _ => 0

end Lane

end OAI.NumberTheory.Langlands.ArithmeticIntersections
