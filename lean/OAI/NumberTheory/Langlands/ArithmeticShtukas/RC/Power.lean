module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Narrow

/-! Uniform narrow comparison property, used both for unary HC and at each
inductive step. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

variable {N A M B : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    {a : TFun N A} {m : TFun N M} {b : TFun N B}

/-- Narrow comparison holds also upon restricting to any earlier
coefficient category I externally placed in A. -/
def Power (p : Stage a m b) : Prop :=
  ∀ {I K E : Ac.{0}}
    [Tensor I] [Abel I] [Measured I] [TensorMeasured I]
    [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
    [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
    {i : TFun N I} {k : TFun N K} {e : TFun N E},
    Slot i → Slot k →
    ∀ (x : WireSquare i a), x.emb.External → ∀ (t : Stage i m k),
    ∀ {v : WireSquare b e} {w : WireSquare k e},
    Aligned (p.change x) t v w →
    Narrow p.act.emb (p.change x) t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
