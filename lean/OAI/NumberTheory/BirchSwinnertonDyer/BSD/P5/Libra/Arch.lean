module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.AnchorImpl.AnchorsImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PerMatrix

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Velocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap

/-!
# Period velocities
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open Common BSDSpec.Abelian BSDSpec.Libra P4.Spec Module

variable (Y : GS ℚ) [Y.IsSemiAV]

lemma lincomb_basis {n : ℕ} (b : Basis (Fin n) ℚ Y.Lie) (x : Y.LieOver ℂ) :
    Y.spec.lincomb (Lie.ofBasis Y b).b (algebraMap ℚ ℂ)
      ((Y.lieBasisOver ℂ b).equivFun x) = x.val := by
  refine (Lie.lincomb _ b _).trans (congrArg GS.Lie.val ?_)
  simp_rw [← GS.lieBasisOver_apply, ← Basis.equivFun_symm_apply,
    LinearEquiv.symm_apply_apply]

lemma archTag {n : ℕ} (b : Basis (Fin n) ℚ Y.Lie) :
    ArchTag (AnchorImpl.betti Y) (Lie.ofBasis Y b) (Y.perMatrix b) := by
  intro i
  rw [GS.perMatrix_col, lincomb_basis]
  refine (velocity_iff (Y.bc (algebraMap ℚ ℂ)) _ _).mpr ?_
  have h := (Y.bc (algebraMap ℚ ℂ)).isExp_exp (Y.perCol i)
  convert h using 1
  ext t
  rw [AnchorImpl.betti_path, Y.emptyMotive.perZ_single, one_smul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
