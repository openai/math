module

public import OAI.NumberTheory.BSD.C03.Realize.Embedding
public import OAI.NumberTheory.BSD.C03.Realize.Laws
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Strong.Scalable

public section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.Realize

class Theorem : Prop where
  embed {V : Type} {ν : V → ℝ} (R : Raw ν) [R.Laws] (hr : R.Rigid) :
    ∃ (A : AC) (_ : A.Tensor) (_ : A.Ambient) (_ : A.Dense) (_ : A.Scalable),
      Nonempty (R.Embedding A)

end OAI.NumberTheory.BSD.Realize
