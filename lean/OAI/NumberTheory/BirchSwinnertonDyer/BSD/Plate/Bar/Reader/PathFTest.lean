module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathFBuild
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathF

/-!
# Testing filtration via a reader
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath Bar QP
open scoped Common.Analytic

variable (X : QP ℂ) (d : ℕ) (x y : X.pt (.id ℂ))

namespace Bar.Reader
variable {X d x y}

/-- A path lies in the zeroth filtration step iff it annihilates F¹ of
the bar diagram, for any choice of reader. -/
theorem mem_pathF {S : Reader (trivial ℂ) X}
    (s : (S.pt (.id ℂ)).Ends x y) (p : P ℂ d x y) :
    p ∈ X.pathF d x y ↔
      ∀ u ∈ ((S.W d).MH (.id ℂ)).F 1, s.pair d ℂ u p = 0 := by
  exact hit s p

end Bar.Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
