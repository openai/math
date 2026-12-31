module

public import OAI.NumberTheory.Langlands.RepeatGate
public import OAI.NumberTheory.Langlands.Separation.Words

/-! Seed movements on gates and switches, including lower bound along a germ. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Separation

variable {C : Ac} [Tensor C] [Rows C] [QLinear C]
  (S : LMS C) {L m : ℕ}

def LMS.slotMove {A : Row C} (x : S (A.reps (Words L m))) (i : Fin m) : ℝ :=
  dist (S.tile (Bits L) x) (S.gate (.ofEquiv (exchange (Bits L) i)) (S.tile (Bits L) x))

namespace ArithmeticIntersections.Sep

variable (γ H c ε : ℝ) (s : Finset (MatIso (Words L m) (Words L m)))

structure Movements {A : Row C} (r : ℝ) (x : S (A.reps (Words L m))) : Prop where
  switch : r * γ ≤ S.switchMove x
  slots : ∑ i, S.slotMove x i ^ 2 ≤ r ^ 2 * c
  motion : ∀ g ∈ s, dist x (S.gate g x) ≤ r * ε

def Achievement : Prop :=
  ∃ (A : Row C) (x : S (A.reps (Words L m))) (y : S A) (r : ℝ),
    let b := S.rep (Words L m) y
    0 < r ∧ IsScalarBound 0 y ∧ IsScalarBound 0 b ∧
    shift b (-(r*H)) ≤ x ∧ x ≤ shift b (r*H) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Movements S γ c ε s (t*r) (interp b x t)

end ArithmeticIntersections.Sep
end OAI.NumberTheory.Langlands
