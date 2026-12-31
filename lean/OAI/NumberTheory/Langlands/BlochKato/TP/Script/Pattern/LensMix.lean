module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Lens

/-!
# Script: mixed two-pencil image test

TP ACT mixed degree via unary incidence predicates. Syntax.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ED ED.Torsion

variable {V V' : Type}

/-- Index pattern for an expansion in separated variables of a 2×2 matrix.
The left coefficient can depend on the column and the right on the row. -/
structure Pattern (l r : Lens V) where
  J : Type
  [finite : Fintype J]
  left : Bool → J → l.Index
  right : Bool → J → r.Index

attribute [instance] Pattern.finite

namespace Pattern

variable {l r : Lens V} (m : Pattern l r)

def map (g : V → V') : Pattern (l.map g) (r.map g) :=
  ⟨m.J, m.left, m.right⟩

variable {X : Type} [AddCommGroup X]

def apply (a : Bool → l.Index → r.Index → X) (i : Bool) : X :=
  ∑ j, ∑ k, a j (m.left j k) (m.right i k)

/-- PP-definable image given unary column predicates. -/
def spans (leftLine : (l.Index → X) → Prop) (rightLine : (r.Index → X) → Prop)
    (z : Bool → X) : Prop :=
  ∃ a, (∀ j b, leftLine fun k => a j k b) ∧
    (∀ j k, rightLine (a j k)) ∧ m.apply a = z

/-- PP-definable image enlarged by the discarded region (seam kernel). -/
def upTo (Z : Set X)
    (leftLine : (l.Index → X) → Prop) (rightLine : (r.Index → X) → Prop)
    (z : Bool → X) : Prop :=
  ∃ t, m.spans leftLine rightLine t ∧ ∀ i, z i - t i ∈ Z

/-- Bound on image length modulo the seam kernel. -/
def Within (len₂ : Set (Bool → X) → ℝ) (Z : Set X)
    (leftLine : (l.Index → X) → Prop) (rightLine : (r.Index → X) → Prop)
    (limit : ℝ) : Prop :=
  len₂ {z | m.upTo Z leftLine rightLine z} ≤ len₂ {z | ∀ i, z i ∈ Z} + limit

variable [Division] [TorsionData]

/-- The canonical unary column (also used on the Wall side). -/
def col : Bool → P → K0
  | false => thetaFn ^ 2
  | true => thetaX

/-- The dual row. -/
def row : Bool → P → K0
  | false => -col true
  | true => col false

/-- Expansion of the test matrix: pencil on sum then column on difference.
Negate the second mark on request (both signs are measured). Does not include
validity of lenses. -/
structure Expands (neg : Bool) : Prop where
  left : l.double = true
  right : r.double = true
  sum_eq : ∀ i j x y, ∑ k, l.theta (m.left j k) x * r.theta (m.right i k) y =
    let z := if neg then -y else y
    row j (x+z) * col i (x-z)

end Pattern

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
