module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Triangle

/-!
# Fraction certificates on seed representations

The ketch certificate transports a key representation across movements,
even ones like the thin knot with a graded inclusion rather than a full
lens. Here we isolate seed formalism (later instantiated on Era movements).

* `Rigging`: transport of the key vertices and vertical edges;
* `Wears`: also transport each horizontal edge as a fraction;
* `Tacks`: transport edges *jointly* with a prescribed denominator.
The raw criterion `Manifest` will record motion of range-pairs of
(denominator, lifted numerator) on K.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}

variable {x : Lot K I} {y : Lot K J}
  {π : J → I}

variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {C : Type*} [Category* C]
variable {X : (x.core.seeds eff).Rep C} {Y : (y.core.seeds eff).Rep C}

structure Manifest (x : Lot K I) (π : J → I) (y : Lot K J) where
  sends (c d) : x.Peg c → x.Arrow c d →
    y.Peg (rep π c) → y.Arrow (rep π c) (rep π d) → Prop

/-- Unnormalized fraction. -/
structure Ticket (x : Lot K I) (c d : Grain (fun _ : I => K)) where
  peg : x.Peg c
  legal : x.hedge.Legal (x.pure peg)
  num : x.Arrow c d

abbrev Ticket.den {c d} (s : Ticket x c d) : x.Arrow c c :=
  ⟨_, s.legal⟩

abbrev trivialPeg (x : Lot K I) (c) : x.Peg c := fun _ => aid _

abbrev hor (X : (x.core.seeds eff).Rep C) (c d : x.core.V) (a : D)
    (f : x.Arrow c.val d.val) :
    X.obj (c, a) ⟶ X.obj (d, a) :=
  X.map (.horizontal (G := x.core.graph) (H := relief eff) (x := c) (y := d) f a)

structure Shifted (x : Lot K I) (π : J → I) (y : Lot K J) : Prop where
  grown (c : x.core.V) : y.hedge.Grown (y.grain (rep π c.val))

abbrev Shifted.next (h : Shifted x π y) (c : x.core.V) : y.core.V :=
  ⟨_, h.grown c⟩

structure Rigging (π : J → I) (X : (x.core.seeds eff).Rep C)
    (Y : (y.core.seeds eff).Rep C) where
  shift : Shifted x π y
  iso (c a) : X.obj (c, a) ≅ Y.obj (shift.next c, a)
  vertical (c) {a b} (g : (relief eff).edge a b) :
    Fraction (X.map (.vertical (G := x.core.graph) c g)) (iso c a) (iso c b) (𝟙 _)
      (Y.map (.vertical (G := y.core.graph) (shift.next c) g))

abbrev Rigging.next (r : Rigging π X Y) := r.shift.next

structure Wears (M : Manifest x π y) (X : (x.core.seeds eff).Rep C)
    (Y : (y.core.seeds eff).Rep C) extends Rigging π X Y where
  sale (c d : x.core.V) (f : x.Arrow c.val d.val) :
    ∃ s : Ticket y (rep π c.val) (rep π d.val),
      M.sends c.val d.val (trivialPeg x _) f s.peg s.num ∧
      ∀ a,
        IsIso (hor Y (shift.next c) (shift.next c) a s.den) ∧
        Fraction (hor X c d a f) (iso c a) (iso d a)
          (hor Y (shift.next c) (shift.next c) a s.den)
          (hor Y (shift.next c) (shift.next d) a s.num)

structure Tacks (M : Manifest x π y) (X : (x.core.seeds eff).Rep C)
    (Y : (y.core.seeds eff).Rep C) extends Rigging π X Y where
  shunt (c d : x.core.V) (s : Ticket x c.val d.val) :
    ∃ t : Ticket y (rep π c.val) (rep π d.val),
      M.sends c.val d.val s.peg s.num t.peg t.num ∧
      ∀ a, ∃ q,
        IsIso q ∧
        Fraction (hor X c c a s.den) (iso c a) (iso c a)
          q (hor Y (shift.next c) (shift.next c) a t.den) ∧
        Fraction (hor X c d a s.num) (iso c a) (iso d a)
          q (hor Y (shift.next c) (shift.next d) a t.num)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
