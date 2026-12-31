module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import Mathlib.Algebra.Group.Subgroup.Defs

/-! # Abbreviations for subgroup length -/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable (E : Point) {X : Type} [AddCommGroup X] [Module E.R X]

/-- Entropy of a subgroup: cost of vanishing. -/
def size (S : AddSubgroup X) : ℝ≥0∞ := E.h S ({0} : Set X)

/-- Real length, for use when size is finite. -/
def dime (S : AddSubgroup X) : ℝ := (E.size S).toReal

/-- Real cost of imposing a subgroup, for use in finite length. -/
def loss (S T : AddSubgroup X) : ℝ := (E.h (S : Set X) (T : Set X)).toReal

/-- Stone ambient and compact subgroup of finite length. -/
structure Tidy (S : AddSubgroup X) : Prop where
  stone : E.Stone X
  compact : E.Compact (S : Set X)
  finite : E.size S ≠ ⊤

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
