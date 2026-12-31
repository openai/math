module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Context
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Rectangular marker grids
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}

/-- Rectangle laws. A multiplier is convenient for taking thin strips. -/
structure Rect (g : Grid C (Context A μ)) (mass : ℝ) : Prop where
  length (c) : len C (g.obj c) = mass * vol c
  inf (c d) : g.wire (c ⊓ d) = g.wire c ⊓ g.wire d

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
