module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realize

/-!
# The matrix arising from a projective frame
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S]
variable {B : Type*} [Category* B] [Preadditive B]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {X : WideTwist P S hi ⥤ B}

namespace IsProjectiveFrame

variable (h : IsProjectiveFrame lo hi G X) (A : Atlas P)
include h

theorem extendible :
    (A.rays I S).Extendible (Twist.WideWith hi) (X ⋙ reps B) := by
  exact h.crSquares.extendible A

theorem isSheaf_matrix : (A.rays I S).IsSheaf (A.matrix hi X) :=
  (h.extendible A).isSheaf_extension

@[expose]
def wideMatrix (h : IsProjectiveFrame lo hi G X) (A : Atlas P) :
    includePred (Twist.WideWith hi) ⋙ Γ (A.matrix hi X) ≅ X ⋙ reps B :=
  (h.extendible A).Γiso

variable [LinearOrder I]

theorem isPMat_matrix : IsPMat (A.rays I S) (A.matrix hi X) := by
  exact h.crSquares.isPMat_matrix A

theorem frame_matrix : IsFrame lo hi G (RΓ (A.matrix hi X)) := by
  exact h.matrix_isFrame A

end IsProjectiveFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
