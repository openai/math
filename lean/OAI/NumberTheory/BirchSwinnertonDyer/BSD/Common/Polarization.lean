module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext

variable {R : Type} [CommRing R] {G H : GS R}

/-- P(x, fx) as a line bundle. -/
@[instance_reducible]
def diagonal (P : Biext G H) (f : G ⟶ H) : LineBundle G.space :=
  P.line.pull (Sch.prodLift (𝟙 _) f.space)

end Biext

namespace AV

variable {K : Type} [Field K] {A : AV K}

structure IsPolarization (f : A.Hom A.dual) : Prop where
  symmetric : A.poincare.IsAdjoint A.poincare.flip f f
  ample : (A.poincare.diagonal f).IsAmpleClosed

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
