module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Setup.Seed
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.ArmCutSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PassagesSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF
open Euler Filter

def Spec : Prop :=
  ∀ {S : Station} {σs : ℕ → ℝ}, S.Good → Wedge.Ordered S.m → SmallSpin σs →
    J.Late S (Wedge.frame S.m) σs → S.Relay σs →
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, (S.setup (σs n) R).Seed

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
