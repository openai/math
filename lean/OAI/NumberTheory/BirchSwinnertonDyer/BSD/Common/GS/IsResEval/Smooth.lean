module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Smooth

/-!
# Recognizing a Weil restriction on smooth tests
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open AlgebraicGeometry CategoryTheory

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A]
    {X : GS A} {Y : GS R} [X.IsSmooth] [Y.IsSmooth]

theorem IsResEval.of_smooth {u : Y.bc (algebraMap R A) ⟶ X}
    (h : ∀ Z : Sch R, Smooth Z.scheme.hom →
      Function.Bijective (fun f : Z ⟶ Y.space => f.bc (algebraMap R A) ≫ u.space)) :
    IsResEval u := by
  exact ⟨fun f => Sch.Recognition.resBijective (Y := Y.space) (X := X.space) (u := u.space) h f⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
