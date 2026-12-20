module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded

/-! Rational tensor walls with marker. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Filter Sheet
open scoped Topology

variable {T : Tower} {C : Sheet} [C.Length] [C.Tensor] [C.Linear KB]

/-- Rational tensor walls with marker (grades on all axes). -/
structure Padded.IsMarked (W : Padded T C) (pool : Set ℕ) : Prop
    extends W.CoverLaws pool WallDom.rat WallDom.rat (fun s ↦ (WallDom.rat s).Valid)
      W.toTensorWalls where
  std : W.toTensorWalls.IsStd pool false

end OAI.NumberTheory.BSD.RADCOM.C05
