module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.RegularityTheorem.Regularity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HaveRect.RectAPI

/-!
# A common theorem bundle
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


/-- A few frequently needed unconditional theorems around Frames.
See `InternalClosure` for discharge.
To introduce the hypotheses locally for typeclass search,
one can write e.g. `cases h.rig` for `h : A.Shines R`. -/
structure Rigging : Prop where
  point : Point.Completion
  bar : Bar.Portal
  rect : HaveRect
  raw : RawPortal
  grid : Grid.Theory
  regularity : Fabric.RegularityTheorem
  forest : Fabric.ForestTheorem

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
