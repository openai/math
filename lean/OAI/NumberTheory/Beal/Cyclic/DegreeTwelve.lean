module

public import OAI.NumberTheory.Beal.PrimitiveSum
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

structure DegreeTwelve : Prop where
  bound {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    60 ≤ logHt T N Q →
    0.2001 * log T ≤ 4.39 + log (sqrt N + sqrt Q) / 3
  lt {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    max N Q ≤ 2*T →
    max T (max N Q) < 2^206
  sharp {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    256*N ≤ Q →
    max T (max N Q) < 2^191

end OAI.NumberTheory.Beal.Cyclic
