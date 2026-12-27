module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CompletionLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Plus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LocalCompletion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI

/-!
# Periods of the plus lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open P4 CategoryTheory
open Function

open Module hiding Finite

namespace AV

variable (A : AV ℚ) {ι : Type}

/-- Periods on a Betti-plus basis in Lie coordinates. -/
def pitch (b : Basis ι ℚ A.Lie) (y : Basis ι ℤ A.cof.plus) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (A.lieBasisOver ℂ b).repr (A.perZ (y j).val) i

lemma pitch_apply (b : Basis ι ℚ A.Lie) (y : Basis ι ℤ A.cof.plus) (i j) :
    A.pitch b y i j = (A.lieBasisOver ℂ b).repr (A.perZ (y j).val) i := rfl

lemma lie_toMatrix (S : Type) [CommRing S] [Algebra ℚ S] (b c : Basis ι ℚ A.Lie) :
    (A.lieBasisOver S b).toMatrix (A.lieBasisOver S c) =
      (b.toMatrix c).map (algebraMap ℚ S) := by
  ext i j
  rw [Basis.toMatrix_apply,GS.lieBasisOver_apply,GS.lieBasisOver_repr]
  rfl

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma pitch_basis (b c : Basis ι ℚ A.Lie) (y : Basis ι ℤ A.cof.plus) :
    A.pitch b y = (b.toMatrix c).map (algebraMap ℚ ℂ) * A.pitch c y := by
  rw [← lie_toMatrix]
  exact ((A.lieBasisOver ℂ b).toMatrix_mul_toMatrix _
    (fun i => A.perZ (y i).val)).symm

omit [DecidableEq ι] in
lemma exists_neron_basis (b : Basis ι ℚ A.Lie) : ∃ c : Basis ι ℚ A.Lie, A.IsNeronBasis c := by
  let e : ι ≃ Fin A.dim := Fintype.equivFinOfCardEq
    ((finrank_eq_card_basis b).symm.trans A.finrank_lie)
  refine ⟨A.neronBasis.reindex e.symm,?_⟩
  change Submodule.span ℤ (Set.range ⇑(A.neronBasis.reindex e.symm)) = _
  rw [Basis.coe_reindex, Equiv.symm_symm,Set.range_comp,e.surjective.range_eq,Set.image_univ]
  exact A.neronBasis_spec

lemma det_pitch_neron {b : Basis ι ℚ A.Lie} (hb : A.IsNeronBasis b)
    (y : Basis ι ℤ A.cof.plus) :
    ∃ t : ℝ, (A.pitch b y).det = t ∧
      A.period = A.realComponents * |t| := by
  let c := y.map A.realPlus.symm
  refine ⟨_,?_, A.period_eq_det' c b hb⟩
  rw [Basis.det_apply,← Complex.coe_algebraMap,RingHom.map_det]
  congr 1
  ext i j
  have h : A.perZ (y j).val = A.lieExtendOver ℝ ℂ (c j) := by
    simpa [c] using A.perZ_realPlus (c j)
  rw [pitch_apply,h,GS.lieBasisOver_repr_lieExtendOver]
  rfl

lemma det_pitch_ne_zero (b : Basis ι ℚ A.Lie) (y : Basis ι ℤ A.cof.plus) :
    (A.pitch b y).det ≠ 0 := by
  obtain ⟨c,hc⟩ := A.exists_neron_basis b
  obtain ⟨t,ht,h⟩ := A.det_pitch_neron hc y
  rw [A.pitch_basis b c, ← lie_toMatrix, Matrix.det_mul, ← Basis.det_apply, ht]
  refine mul_ne_zero (Basis.isUnit_det ..).ne_zero (Complex.ofReal_ne_zero.mpr ?_)
  intro he
  rw [he,abs_zero,mul_zero] at h
  exact A.period_ne_zero h

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
