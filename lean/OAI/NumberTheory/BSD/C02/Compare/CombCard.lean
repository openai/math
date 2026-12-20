module

public import OAI.NumberTheory.BSD.C02.Compare.Comb
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-! # Size of column alphabet -/

public section
namespace OAI.NumberTheory.BSD.C02

theorem Comb.card_col {K : Type} [CommSemiring K] [Nontrivial K] {A : Slot}
    (b : Comb K A) : Fintype.card b.col = Fintype.card A := by
  classical
  exact Matrix.square_of_invertible b.inv b.mat b.left b.right

end OAI.NumberTheory.BSD.C02
