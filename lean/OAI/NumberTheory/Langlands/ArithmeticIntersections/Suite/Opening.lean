module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.Base.PalettesBase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Physical
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# The opening simultaneous provision in emitter orientation

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel
set_option autoImplicit false

/-- On the prescribed base: literal, full selected physical systems, spindle,
motion and joint Jensen validity. -/
def Opening : Prop :=
  ∀ [HaveSun] (B : Base) [B.Valid] (T : PlaceTower),
    ∃ (P : BX.Physical B T) (s : Spindle B.R) (d : Flow B s) (a : Archive B),
      P.Valid ∧ s.Valid B.pal Set.univ 1 ∧ d.Good T ∧ a.Valid ∧
      Marking.Joint (a.marking ⊔ (d.marking T ⊔ P.marking))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
