module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Size
public import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Submodule notation for length
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable (E : Point) {X : Type} [AddCommGroup X] [Module E.R X]

/-- Real length of a submodule. -/
abbrev coin (s : Submodule E.R X) : ℝ := E.dime s.toAddSubgroup

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
