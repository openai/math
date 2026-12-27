module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.FadeImpl

/-!
# Refinement and finiteness
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

namespace Canopy

variable {k : Type} [Field k] (B : Vista k) (X : QP k) (A : Type) [CommRing A] [Finite A]

theorem finite_betti : Finite (X.B B.emb A) := by
  exact Impl.finite_betti B X A

/-- Kill degree-one cohomology on a canopy. -/
theorem fade :
    ∃ P : Canopy B X,
      ∀ b, (X.B B.emb A).Deg 1 b → P.p.B B.emb A b = 0 := by
  exact Impl.fade B X A

end Canopy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
