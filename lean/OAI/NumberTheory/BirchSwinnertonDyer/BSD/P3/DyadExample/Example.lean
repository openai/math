module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Main
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geo

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample

open Raw _root_.CategoryTheory CategoryTheory Common Replay SharedCat
open scoped Formal.Lengths

variable {C : P4.Context}
  (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
  (r : Ref ℚ)

abbrev atlas : Atlas ℚ S := geographic i (FieldUnram.self _ _) r

variable {J : Finset ℝ} (D : Sheet C)
  (live : ↑J ⊆ C.model.axes)
  (three : 3 ≤ J.card)

include live three in
theorem actual :
    Demonstrates ((atlas i r).comparisonArrow D J) D.nlen FinLen :=
  demonstrate _ D.measures (fun j hj _ ha =>
    ((geographic_comparison i _ r mem D live
      (Finset.card_pos.mp (by omega))).compact _ ha).iso j (by omega))

include live three in
theorem formal :
    Demonstrates ((atlas i r).comparisonArrowF D J) D.nlenF FinLen :=
  demonstrate _ D.measuresF (fun j hj _ ha =>
    ((geographic_fcomparison i _ r mem D live
      (Finset.card_pos.mp (by omega))).compact _ ha).iso j (by omega))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample
