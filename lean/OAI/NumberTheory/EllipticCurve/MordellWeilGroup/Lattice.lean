module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.EllipticCurve

variable {k : Type*} [Field k] [DecidableEq k] (E : WeierstrassCurve k)

abbrev mordellWeilTorsion : Submodule ℤ E.toAffine.Point :=
  Submodule.torsion ℤ E.toAffine.Point

abbrev MordellWeilLattice := E.toAffine.Point ⧸ mordellWeilTorsion E

theorem rank_mordellWeilLattice :
    Module.rank ℤ (MordellWeilLattice E) = Module.rank ℤ E.toAffine.Point :=
  rank_quotient_eq_of_le_torsion le_rfl

theorem finrank_mordellWeilLattice :
    Module.finrank ℤ (MordellWeilLattice E) = Module.finrank ℤ E.toAffine.Point :=
  finrank_quotient_eq_of_le_torsion le_rfl

end OAI.NumberTheory.EllipticCurve
