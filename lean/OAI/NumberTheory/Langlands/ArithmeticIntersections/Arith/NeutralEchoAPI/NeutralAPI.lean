module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagNRet
public import OAI.NumberTheory.Langlands.Transverse.Echo

/-!
# Neutral return to staircase
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


/-- Two steps, separating out the pure neutral-domain hypothesis. -/
class NeutralEchoAPI : Prop where
  of_ret (R : Arith) [NeutralTensor R] [DiagRet R] : DiagNRet R
  echo (R : Arith) [Full R] [Trimmed R] [DiagNRet R] : Nonempty (Transverse.Echo (len R.N))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
