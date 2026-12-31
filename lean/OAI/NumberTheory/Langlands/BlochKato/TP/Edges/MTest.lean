module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mark

/-!
# Mixed height matrix

Entries are separated function products in two unary width-4 section spaces.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

variable [Division] [TorsionData]

/-- Column of the basic width-2 pencil. -/
def col : Bool → P → K0
  | false => fun p => thetaFn p ^ 2
  | true => thetaX

/-- Skew row. -/
def row : Bool → P → K0
  | false => fun p => -col true p
  | true => col false

/-- Two-pencil matrix in the direction of the sum (or difference for `true`). -/
def mm (neg i j : Bool) (p q : P) : K0 :=
  let r := if neg then -q else q
  row j (p + r) * col i (p - r)

structure MTest (neg : Bool) where
  J : Type
  [finite : Fintype J]
  left : Bool → J → P → K0
  right : Bool → J → P → K0
  left_mem : ∀ i k, left i k ∈ unary 4
  right_mem : ∀ i k, right i k ∈ unary 4
  sum_eq : ∀ i j p q, ∑ k, left j k p * right i k q = mm neg i j p q

attribute [instance] MTest.finite

variable {R : Type} [CommRing R] [Algebra K0 R] (x y : Mark R)

/-- Matrix actor of costs `(4hₓ,4hᵧ)`. -/
def mmActor (neg i j : Bool) : R := x.double y 4 4 (mm neg i j)


theorem MTest.sum_actor {neg} (t : MTest neg) (i j : Bool) :
    ∑ k, x.eval 4 (t.left j k) * y.eval 4 (t.right i k) =
      mmActor x y neg i j := by
  simp_rw [← Mark.double_apply]
  rw [← map_sum, mmActor]
  congr 1
  ext p q
  simpa using t.sum_eq i j p q
