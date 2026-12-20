module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrix for row mixing, via flattening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil.AR Sheet

/-- Comparison with the single-index product layout. -/
structure RowBridge {C : Sheet} [C.Linear ℚ] (A : C.Ob) (k D : ℕ) where
  arr : C.Arr
  on : arr :ₒ (rows A k D).total ⟶ A.cols (Fin k × Fin D)
  iso : arr.Iso
  inc (i j) : arr ⊚ (rows A k D).inc i ⊚ (row A D).inc j =
    (A.colsStack _).inc (i,j)
  mix (g : Mixer k D) :
    arr ⊚ rowMix A g = A.mtrx (LinearMap.toMatrix' g.toLinearMap) ⊚ arr

end OAI.NumberTheory.BSD.RADCOM.Sep
