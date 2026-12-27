module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.CycloField
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.BeaconImpl

/-! Elliptic curve with full torsion over the cyclotomic modular field. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F

theorem full_torsion [DecidableEq cyclo] :
    ∃ (W : WeierstrassCurve cyclo) (_ : W.IsShortNF) (_ : W.IsElliptic),
      W.j.val = j ∧
      ∀ n : ℕ, 0 < n → ∃ e : Mark n →+ W.toAffine.Point, Function.Injective e := by
  exact full_torsion_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F
