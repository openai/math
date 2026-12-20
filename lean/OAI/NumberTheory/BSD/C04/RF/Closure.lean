module
public import OAI.NumberTheory.BSD.C04.RF.Stage
public import OAI.NumberTheory.BSD.C03.Slope.Conv

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

class RFUnique : Prop where
  kerMass {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {X Y : RDiag A pr}
    (hx : X.Pre V) (hy : Y.Pre V) (B : Box) (w : ℝ) :
    X.kerMass B w * Y.rho = Y.kerMass B w * X.rho

class RFClosed : Prop where
  rfExact (A : AC) [A.Tensor] [A.Ambient] : A.RFExact

attribute [instance] RFClosed.rfExact

end OAI.NumberTheory.BSD
