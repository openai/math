module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Interior
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Induction

/-!
# Basis for inducing
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

attribute [local instance] sheetAlg

abbrev Row := Fin (Module.finrank c.B.A c.Z.A)

lemma row_nonempty : Nonempty c.Row := by
  have := c.full.2.2
  have := c.full.2.1
  exact Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := c.B.A) (M := c.Z.A))

def basis : Module.Basis c.Row c.B.A c.Z.A :=
  have := c.full.2.1
  have := c.full.2.2
  Module.finBasis _ _

def bar (i : c.Row) : c.U.A := c.gap.loc.ψ (c.basis i)
lemma frame : c.down.ψ.Etale ∧ IsHomBasis c.down c.bar := by
  let := c.B.loc.ψ.toAlgebra
  let := c.gap.loc.ψ.toAlgebra
  let := c.down.ψ.toAlgebra
  let := (c.gap.loc.ψ.comp c.pi.ψ).toAlgebra
  have : IsScalarTower c.B.A c.Z.A c.U.A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower c.B.A c.B.open.A c.U.A :=
    .of_algebraMap_eq' (congrArg Hom.ψ c.down_comm.symm)
  have := c.B.loc_away
  have : IsLocalization (Algebra.algebraMapSubmonoid c.Z.A
      (Submonoid.powers (c.B.X none))) c.U.A := by
    rw [Algebra.algebraMapSubmonoid_powers]
    exact c.gap.inlet.away
  have := (Algebra.isPushout_of_isLocalization
    (Submonoid.powers (c.B.X none)) c.B.open.A c.Z.A c.U.A).symm
  constructor
  · have := this.symm
    exact RingHom.Etale.isStableUnderBaseChange c.B.A c.Z.A c.B.open.A c.U.A c.full.1
  · refine ⟨(c.basis.baseChange c.B.open.A).map
      (Algebra.IsPushout.equiv _ _ _ c.U.A).toLinearEquiv, fun i => ?_⟩
    rw [Module.Basis.map_apply,Module.Basis.baseChange_apply,
      AlgEquiv.toLinearEquiv_apply,Algebra.IsPushout.equiv_tmul,map_one,one_mul]
    rfl

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
