module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Package

/-!
# Propagation theorem with deep corrections
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory AlgebraicGeometry

namespace BSD.P4.Interp.Propagation

theorem exists_package {T : Tower} (S : DivTable T) {ι : Type} [Finite ι] (U : ι → DivTable T)
    {Y : Sch ℚ} [LocallyOfFiniteType Y.scheme.hom] [QuasiCompact Y.scheme.hom]
    (f : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))) :
    Nonempty (Package S U f) := by
  exact package_impl S U f

end BSD.P4.Interp.Propagation

end OAI.NumberTheory.BirchSwinnertonDyer
