module

public import OAI.ArithmeticGeometry.Langlands.Adic.AxTransport
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors
import OAI.ArithmeticGeometry.Langlands.Adic.AxProof
import OAI.ArithmeticGeometry.Langlands.Sen.AxClosure

/-!
# Ax-annulus closure
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open FF

theorem axTransportFinal [Theory] [Theta] [Estimates] [Divisors] : AxTransport := by
  have := Sen.axAPI
  exact axTransport

end OAI.ArithmeticGeometry.Langlands.Adic
