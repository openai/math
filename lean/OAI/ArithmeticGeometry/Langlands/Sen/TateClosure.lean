module

public import OAI.ArithmeticGeometry.Langlands.Sen.TateZeroClosure
public import OAI.ArithmeticGeometry.Langlands.Sen.TiltTrace
import OAI.NumberTheory.Langlands.Tilt.CpDense
import OAI.ArithmeticGeometry.Langlands.Sen.AxClosure

namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

public theorem tiltDense : TiltDense :=
  ⟨Tilt.dense_algebraic_eps⟩

public theorem tateH1 : TateH1 :=
  @Tate.h1 axAPI (@acyclic tiltDense)

end OAI.ArithmeticGeometry.Langlands.Sen
