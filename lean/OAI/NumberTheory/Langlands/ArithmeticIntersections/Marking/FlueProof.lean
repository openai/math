module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.FlueAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps

/-!
# Valid flues from sample level operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

open Arith Arith.PlaceBridge.Sample

theorem flue [GoodModelAPI] : FlueAPI where
  valid s :=
    { pos := one_pos
      zero := fun q => s.reaches_zero q
      tends := fun hx hy => by
        simp only [one_mul]
        exact Reaches.tendsto_gap hx hy
      sh := fun hx t => by
        simp only [div_one]
        exact Reaches.shift hx t
      inf := fun hx hy => Reaches.inf hx hy
      mul := fun {A B C D} q d =>
        ⟨RowBridge.prod (A := A) (B := B) (A' := C) (B' := D) q d,
          fun {_ _ _ _} hx hu => Reaches.mul hx hu⟩ }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
