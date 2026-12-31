module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Hit

/-!
# Audit markers: reading a plate machine directly in predicate semantics

To make some definitional identifications easy to check for statement review:
`P.machine` really uses the generic indicator category and local predicate
categories (dually) of `Rated.indicators` and `Rated.windows`. And the
actual degree (`-height`), specialization, clocks and tape predicates.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FixedAudit
open EN Arrows

variable [Fire] {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good] (P : Plate N T C) (n : ℕ)

local notation "M" => P.machine
local notation "R" => P.machine.ar n
local notation "S" => P.machine.shift n
local notation "I" => P.console.rated.indicators
local notation "U_" v:max => B.place _ (FinPlace.toPlace v)
local notation "W_" v:max => P.console.rated.windows (U_ v)

theorem generic :
    (M).C = C ∧ (M).toEngine = P.console.base.toEngine ∧
    (R).C = o.plan.rows ∧ (R).G = (I).D ∧ (R).abelG = (I).abel ∧
    (R).measuredG = (I).measured ∧ (R).gen = (I).gen :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (v : FinPlace (T.K n))

theorem window :
    (R).L v = (W_ v).D ∧ (R).abelL v = (W_ v).abel ∧
    (R).measuredL v = (W_ v).measured ∧ (R).win v = (W_ v).win ∧
    (S).clock v = (W_ v).clock ∧ (S).shift v = (W_ v).shift ∧
    (S).iso v = (W_ v).iso :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section

variable {A : ALab o.kit} (w : o.plan.Wire A)

theorem height (x : Sb ((R).gen w.row)) :
    N.height ((I).lens.readWire w x).state = - (R).d w.row x :=
  P.console.rated.height_generic T w x

theorem specialization (x : Sb ((R).gen w.row)) (a b : ℝ) :
    (((W_ v).lens a b).readWire w ((R).sp v (X := w.row) x a b)).state =
      warm (N.sun (U_ v) (dilate (b-a) ((I).lens.readWire w x).state)) a :=
  P.console.rated.state_sp T w n v x a b

end

variable (F : GField) (m : o.Axes) (w : o.Width)

theorem ink (x : (M).Slab F m w) :
    P.console.ink x = (I).lens.readWire (wire F m w) x :=
  rfl

theorem face (t : ℝ) {p : Nat.Primes} (v : AbovePrime (T.K n) p)
    (x : Sb ((R).win v.1 (tape F m w) 0 t)) :
    (P.console.disk v).face x =
      ((W_ v.1).lens 0 t).readWire (wire F m w) x :=
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FixedAudit
