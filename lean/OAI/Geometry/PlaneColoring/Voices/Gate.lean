module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
Frames for the truncated icosahedron in the Voice Theorem.

A gate records a base color and an oriented ordering of the other five colors
(the link of the base), starting at the target. We don't make a particular
icosahedron part of the data: rather, the family of good triples is read off
from the current gate. It is invariant under both moves.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Voices

inductive Side
  | plus | minus
  deriving DecidableEq

/-- Base and link. The target is `link 0`. -/
@[ext]
structure Gate where
  base : Fin 6
  link : Fin 5 → Fin 6
  inj : Function.Injective link
  ne : ∀ i, base ≠ link i

open Side

def Side.flip : Side → Side
  | plus => minus
  | minus => plus

@[simp] theorem Side.flip_flip (s : Side) : s.flip.flip = s := by cases s <;> rfl

namespace Gate

variable (g : Gate)

/-- Across the target edge. -/
def A : Gate where
  base := g.link 0
  link := ![g.base, g.link 4, g.link 2, g.link 3, g.link 1]
  inj := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [g.inj.eq_iff, g.ne, Ne.symm (g.ne _)]
  ne := by
    intro i
    fin_cases i <;> simp [g.inj.eq_iff, Ne.symm (g.ne _)]

def shift (i : Fin 5) : Gate where
  base := g.base
  link j := g.link (i + j)
  inj _ _ h := add_left_cancel (g.inj h)
  ne _ := g.ne _

/-- Positive turn. -/
def R : Gate := g.shift 1

/-- Negative turn. -/
def L : Gate := g.shift 4

/-- The two triangles of a gate. -/
def tri : Side → Finset (Fin 6)
  | plus => {g.base, g.link 0, g.link 1}
  | minus => {g.base, g.link 0, g.link 4}

/-- The bad triples for the pattern of the current gate. -/
def Bad (T : Finset (Fin 6)) : Prop :=
  ∃ i : Fin 5, T = {g.base, g.link i, g.link (i + 2)} ∨
      T = {g.link i, g.link (i + 1), g.link (i + 2)}

end Gate

end OAI.Geometry.PlaneColoring.Voices
