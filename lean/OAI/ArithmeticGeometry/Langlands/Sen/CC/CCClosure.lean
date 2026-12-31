module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCAPI
public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.NumberTheory.Langlands.RingFacts
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors
import OAI.ArithmeticGeometry.Langlands.Sen.CC.Matching
import OAI.ArithmeticGeometry.Langlands.Sen.CC.Eigenframe.Criterion
import OAI.ArithmeticGeometry.Langlands.Sen.AxClosure
import OAI.ArithmeticGeometry.Langlands.Sen.TateClosure

/-!
# Fixed-annulus cyclotomic frame theorem

Over the FF and Period APIs (so in particular available in
`open scoped OAI.ArithmeticGeometry.Langlands.FF.Canonical
OAI.NumberTheory.Langlands.Period.Canonical` given those closures).
-/

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF

attribute [local instance] axAPI tiltDense

public theorem api [Theory] [Estimates] [Theta] [TLaws] [Divisors]
    [PeriodRings] [PeriodRingFacts] [PeriodRealization]
    (p : ℕ) [Fact p.Prime] :
    API p (BdRPlus.ofCircle p) where
  boundary := boundary
  exists_frame := by
    intro b d _ _ _ ρ hc hint
    obtain ⟨m⟩ := exists_model b (Rep.mk ρ hc hint)
    exact ⟨_, _, m.matching (boundary b), Eigenframe.criterion m, m.compatible⟩

end OAI.ArithmeticGeometry.Langlands.Sen.CC
