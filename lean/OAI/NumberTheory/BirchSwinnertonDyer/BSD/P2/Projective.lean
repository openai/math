module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat

/-!
# Projective frame

A wide diagram in an additive category ("projectives") coming from
a frame after the universal test realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

variable {B : Type*} [Category* B] [Preadditive B]

def IsProjectiveFrame (lo hi : I → W) (G : Rules (Twist I P S))
    (X : WideTwist P S hi ⥤ B) : Prop :=
  ∃ R : ChDiagram (Twist I P S) (Obj B), IsFrame lo hi G R ∧
    Nonempty (H0wide hi R ≅ X ⋙ reps B)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
