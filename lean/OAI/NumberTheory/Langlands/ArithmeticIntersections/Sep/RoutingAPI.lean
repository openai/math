module

public import OAI.NumberTheory.Langlands.MatIso.MatIsoOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Price

/-!
# Estimates via short-scale routing

For geometric volume based on tensor prices in the plane.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Real Tensor
open scoped Classical

variable (F : Type) [Field F] (D : Type)

namespace Tri

/-- Bare wires: rows (j, i), j to center, i to bath. (Opposite row order
from `twoWire`.) -/
def bare : Tri F (D × D) D D where
  mat := Matrix.of fun p c => if p.1 = (c,p.2) then 1 else 0
  score _ := 0

variable [CharZero F]

def gate {F : Type} [Field F] [CharZero F] {R S D C : Type} [Fintype R] [Finite S]
    (X : Tri F R D C) (g : MatIso R S) : Tri F S D C :=
  X.row (g.mat.map (Rat.castHom F))

variable {D} [Fintype D]

/-- Three branches: bare; bare moved by `g`, at strike `s`; all basis vectors,
at strike `z`. -/
def test (g : MatIso (D × D) (D × D)) (s z : ℝ) :
    Tri F (D × D) D (D ⊕ D ⊕ ((D × D) × D)) :=
  (bare F D).cat ((((bare F D).gate g).shift (-s)).cat ((base F ..).shift (-z)))

end Tri

variable {D}

/-- Swap just the B component between the copies. -/
def cross {A B : Type} (e : D ≃ A × B) : D × D ≃ D × D where
  toFun x := (e.symm ((e x.1).1, (e x.2).2), e.symm ((e x.2).1, (e x.1).2))
  invFun x := (e.symm ((e x.1).1, (e x.2).2), e.symm ((e x.2).1, (e x.1).2))
  left_inv _ := by simp
  right_inv _ := by simp

variable (D) [Fintype D] [Nonempty D]

variable {F} [CharZero F]

def TestBound (p : Price ℂ F) (C : ℝ) (g : MatIso (D × D) (D × D)) (k : ℝ) : Prop :=
  ∀ s z l : ℝ, 1 ≤ l →
    (Tri.test F g s z).vol p ≤
      C*l * (exp ((k/l - s)/(C*l)) + exp ((2 * log (Fintype.card D) - z)/(C*l)))

structure Routed (p : Price ℂ F) (C : ℝ) : Prop where
  bare : (Tri.bare F D).vol p = 0
  gate (g : MatIso D D) : TestBound D p C ((MatIso.refl D).kronecker g) 0
  swap {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : D ≃ A × B) :
    TestBound D p C (.ofEquiv (cross e)) (log (Fintype.card B))

class RoutingAPI : Prop where
  bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Type} [Field F] [CharZero F] {p : Price ℂ F},
      p.MetricLaw .trivial →
      ∀ D [Fintype D] [Nonempty D], Routed D p C

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
