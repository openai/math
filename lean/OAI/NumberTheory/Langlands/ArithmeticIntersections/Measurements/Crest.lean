module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock.Binary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameIso
public import Mathlib.Analysis.InnerProductSpace.Defs

/-! # Isometric flats of Gaussian charges -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ProbabilityTheory
open scoped NNRat

variable {I : Type} {c : Clock I} {D : Ac} [Tensor D] [Abel D]
  [Measured D] [LengthComplete D] [TensorMeasured D]

structure Crest (F : Frame c D) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  put : E → Assignment F
  gaussian y : (put y).Gaussian (‖y‖^2)
  zero : put 0 = 0
  add y z : put (y+z) = put y + put z
  scale {a : ℝ} (ha : 0 ≤ a) (y) : put (a • y) = (put y).scale a

/-- Data sufficient to construct a crest: binary-wire flags. -/
structure SlotPieces (F : Frame c D) (E : Type*) [NormedAddCommGroup E] where
  x : E → (t : ℚ≥0) → F.Flag (c.binary t)
  law y t : (x y t).law = gaussianReal 0 ((c.binary t).duration * ‖y‖^2).toNNReal
  tensor y {s t r : ℚ≥0} : s+t = r →
    ∀ e : F.Iso ((c.binary s).tensor (c.binary t)) (c.binary r),
      carry e.toIsoA (F.pack _ _ (x y s) (x y t)) = x y r
  add y z : x (y+z) 1 = x y 1 + x z 1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
