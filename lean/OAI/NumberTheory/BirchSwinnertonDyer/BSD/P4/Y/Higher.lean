module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.HigherImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y
open Common

/-- A one-point mark on a split semiabelian variety, and a complex-linear
functional whose imaginary part, on period columns, gives its unit projection.
-/
theorem height :
    ∃ (G : GS ℚ) (_ : G.IsSplitSemiAV) (M : OneMotive G .one)
      (l : Module.Dual ℂ (G.LieOver ℂ)),
      ∀ i, (l (M.perCol i)).im = (M.primaryπ.hom.matrix () i : ℝ) := by
  exact height_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y
