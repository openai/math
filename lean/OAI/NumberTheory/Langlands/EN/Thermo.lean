module

public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.LabelFinite
public import Mathlib.GroupTheory.Index

/-!
# Two-nested-piece thermal marker

Three-step flag: negative on an inner subgroup, zero in the middle layer,
positive on the outer quotient. Expressed via midpoint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {A : Type} [AddCommGroup A] [Finite A]

/-- Read the coset partition; use nonnegative times in `readLine`. -/
def Piece.coset (S : AddSubgroup A) :
    Piece (ofFinite A) (ofFinite (A ⧸ S)) where
  rest := ofFinite S
  coord := ⟨AddSubgroup.addGroupEquivQuotientProdAddSubgroup, trivial⟩

theorem Piece.coset_apply (S : AddSubgroup A) (a : A) : Piece.coset S a = (a : A ⧸ S) := rfl

/-- Heat by `-t` on `S` and by `t` on the quotient by `T`: use `0 ≤ t` and `S ≤ T`. -/
def thermo (G : Geo finiteKit) (S T : AddSubgroup A) (t : ℝ) : State G (ofFinite A) :=
  warm
    (interp
      (readLine G (.coset S) (2*t))
      (readLine G (.coset T) (2*t)) (1/2))
    (-t)

end OAI.NumberTheory.Langlands.EN

