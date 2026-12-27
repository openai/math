module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Filtration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathFBuild

/-!
# The path filtration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath
open scoped Common.Analytic

namespace QP

variable (X : QP ℂ) (d : ℕ) (x : X.pt (.id ℂ))

/-- Step F⁰ on the path torsors. We use this for affine curves. -/
@[no_expose] noncomputable def pathF : Flag d x := by
  exact flag X d x

lemma pathF_unit : (1 : P ℂ d x x) ∈ X.pathF d x x := by
  exact flag_unit X d x

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
