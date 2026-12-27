module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.CubeSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Page

/-!
# The affine GL theorem

For split short sequences in a ℚ-linear additive category, `gl` presents K as
normalized vertical homology modulo the relations for additivity under direct
sum.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C : Type 1} [Category.{0} C] [Preadditive C]

theorem gl [Linear ℚ C] (A : Aces C) (P : Parcel C) (h : A.Halves) : A.GL P := by
  exact pageGL A P h

end BSD.P6.PathMark.Aces

end
end OAI.NumberTheory.BirchSwinnertonDyer
