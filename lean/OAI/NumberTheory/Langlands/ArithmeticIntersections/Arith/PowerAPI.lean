module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichDefs
public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.Transverse.Tails
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.StableWire

/-!
# Transverse power in a rich arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

class PowerAPI : Prop where
  tails (R : Arith) [Rich R] : Transverse.Tails (len R.N)
  strong (R : Arith) [Rich R] : Transverse.Strong (len R.N)

variable [PowerAPI]
namespace Rich
export PowerAPI (strong tails)

variable (R : Arith) [Rich R]

theorem universal : UniversalTransverse (len R.N) :=
  (strong R).universal

theorem compresses {K : Ac.{0}} [Abel K] [Tensor K] [Measured K] [TensorMeasured K]
    {j : TFun R.N K} (h : ∀ X, len K (j X) = len _ X) :
    j.Compresses (len R.N) :=
  (universal R).compresses h

theorem compresses_nG : R.nGenT.Compresses (len R.N) :=
  compresses R (fun _ => rfl)

theorem compresses_nRat : R.nRat.Compresses (len R.N) :=
  compresses R (fun _ => rfl)

end Rich
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
