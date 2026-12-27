module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.PathBuild
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Path

/-!
# Construction access
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]

open Bar
namespace QP

variable (X : QP k) [X.Linked] (b : V → k →+* Qbar) (d : ℕ) (x y : X.Seat)

theorem path_std :
    ((Reader.std x y).W d |>.cord b).Pair (X.path b d x y) (Cord.unit _)
      (fun v => (Reader.std x y).trace (arch (b v)) d ℚ) := by
  exact ((Reader.std x y).build b d).choose_spec

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
