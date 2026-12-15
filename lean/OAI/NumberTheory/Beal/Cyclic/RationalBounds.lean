module

public import OAI.NumberTheory.Beal.PrimitiveSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

structure RationalBounds : Prop where
  c4_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 4 T → Full 4 U → Full 4 V →
    max T (max U V) < 2^74
  c6 {T U V : ℕ} :
    PrimitiveSum T U V → Full 3 T → Full 5 U → Full 6 V →
    0.40026 * log T ≤
      log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3)) + 3.002 + log U / 30

  c3_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 7 T → Full 3 U → Full 3 V →
    max U V ≤ 2*T → max T (max U V) < 2^112

end OAI.NumberTheory.Beal.Cyclic
