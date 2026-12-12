module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InducedTransport
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BlockPairing

/-!
# Induced comparison and trace form

The comparison matrix factors as a block diagonal matrix times the matrix
of basis evaluations on sheets.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace EtaleBasis

open OAI.NumberTheory.Transcendence.Schanuel Groups
open scoped Kronecker

variable {n : Type} [DecidableEq n] [Fintype n]

section
variable {R I : Type} [CommRing R] [DecidableEq I] [Fintype I]
  (M : I → Matrix n n R) (A : Matrix I I R)

lemma crossBlock_unit (h : ∀ i, IsUnit (M i)) : IsUnit (OAI.Analysis.MatrixNorm.rowBlockDiagonal M) := by
  refine IsUnit.of_mul_eq_one (OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun i => ((h i).unit⁻¹).val)) ?_
  rw [← OAI.Analysis.MatrixNorm.rowBlockDiagonal_mul, ← OAI.Analysis.MatrixNorm.rowBlockDiagonal_one]
  exact congrArg _ (funext fun i => (h i).unit.val_inv)

lemma crossBlock_L (i j u v) :
    (OAI.Analysis.MatrixNorm.rowBlockDiagonal M * (A ⊗ₖ (1 : Matrix n n R))) (i,u) (j,v) = M i u v * A i j := by
  simp [mul_apply, Fintype.sum_prod_type, OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply, one_apply]

lemma crossBlock_gram (i j u v) :
    let L := A ⊗ₖ (1 : Matrix n n R)
    (Lᵀ * OAI.Analysis.MatrixNorm.rowBlockDiagonal M * L) (i,u) (j,v) = ∑ k, A k i * (M k u v * A k j) := by
  dsimp
  rw [Matrix.mul_assoc, mul_apply, Fintype.sum_prod_type]
  simp [crossBlock_L, one_apply]

end

variable {H J : Hall} {I : Type}
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] (g : EtaleBasis H J I)
variable (V : Coeff J n)

def traceForm : Matrix (I × n) (I × n) H.A :=
  of fun i j =>
    Algebra.trace H.A J.A (g.b i.1 * (V.J.val i.2 j.2 * g.b j.1))

lemma traceForm_gram {R : Type} [CommRing R] {σ : H.A →+* R}
    {x : I → Sol σ J.A} (h : Sol.IsSplitting x) :
    let L := (of fun i j => x i (g.b j)) ⊗ₖ (1 : Matrix n n R)
    (g.traceForm V).map σ =
      Lᵀ * OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun i => V.J.val.map (x i).toRingHom) * L := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp [crossBlock_gram, traceForm, h.trace]

lemma traceForm_unit : IsUnit (g.traceForm V) := by
  rw [isUnit_iff_isUnit_det]
  refine EtaleTrace.isUnit_of_map_ne_zero _ fun K _ _ σ => ?_
  rw [RingHom.map_det]
  suffices h : IsUnit ((g.traceForm V).map σ) by
    exact ((isUnit_iff_isUnit_det _).mp h).ne_zero
  obtain ⟨x,h⟩ := Sol.exists_isSplitting g.b σ
  rw [g.traceForm_gram V h]
  have A := (isUnit_iff_isUnit_det _).mpr ((Sol.IsSplitting.iff_isUnit_det g.b).mp h)
  have u := (glTens (A.unit, (1 : GL n K))).isUnit
  exact (((isUnit_transpose _).mpr u).mul (crossBlock_unit _ (fun i =>
    (GeneralLinearGroup.map (x i).toRingHom V.J).isUnit))).mul u

def P (s : H.Mark) : GL (I × n) ℂ :=
  ComplexGL.block (fun i => V.P (g.sheetLift i s)) * glTens (g.E s, 1)

lemma P_val (s) :
    (g.P V s).val =
      OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun i => (V.P (g.sheetLift i s)).val) * ((g.E s).val ⊗ₖ 1) := rfl

lemma P_apply (s i j u v) :
    (g.P V s).val (i,u) (j,v) =
      J.eval (g.sheetLift i s) (g.b j) * (V.P (g.sheetLift i s)).val u v := by
  rw [P_val, crossBlock_L, E_val, mul_comm]

open FlagGeneration.CurveDetection.CocycleAction

lemma proj_P (s i) :
    proj n ℂ i * (g.P V s).val =
      (V.P (g.sheetLift i s)).val * fiberProjection n (fun j => J.eval (g.sheetLift i s) (g.b j)) := by
  rw [proj_mul]
  ext u ⟨j,v⟩
  simp [P_apply, mul_apply, fiberProjection, mul_comm]

lemma P_eq (h : V.Good) (s t) (e : H.loc s = H.loc t) :
    g.P V t = GeneralLinearGroup.map (algebraMap ℚ ℂ) ((g.arithmeticSystem V.toArithmeticSystem).shift s t e) * g.P V s := by
  refine Units.ext (proj_ext fun j => ?_)
  obtain ⟨i,d⟩ := g.sheetLift_surj s _ ((g.sheetLift_over j t).trans e.symm)
  change _ = proj n ℂ j * (mc _ e * _)
  rw [← Matrix.mul_assoc, g.row _ e d, Matrix.mul_assoc, proj_P, proj_P, h.P_eq _ _ d,
    Units.val_mul, Matrix.mul_assoc]
  rw [show J.eval (g.sheetLift j t) = J.eval (g.sheetLift i s) from congrArg Sol.toRingHom d.symm]
  rfl

omit [DecidableEq n] in
lemma gram_aux {I : Type} [DecidableEq I] [Fintype I]
    (D T : I → Matrix n n ℂ) (Q : Matrix n n ℂ) (c : ℂ)
    (h : ∀ i, (D i)ᵀ * Q * D i = c • T i)
    (L : Matrix (I × n) (I × n) ℂ) :
    (OAI.Analysis.MatrixNorm.rowBlockDiagonal D * L)ᵀ * OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun _ => Q) * (OAI.Analysis.MatrixNorm.rowBlockDiagonal D * L) =
      c • (Lᵀ * OAI.Analysis.MatrixNorm.rowBlockDiagonal T * L) := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← BlockForm.smul,
    transpose_mul, BlockForm.transpose]
  simp only [← h, OAI.Analysis.MatrixNorm.rowBlockDiagonal_mul, Matrix.mul_assoc]

lemma pol (h : V.Good) (s) :
    (g.P V s).valᵀ * (BlockForm.form I V.B).Q * (g.P V s).val =
      V.c.val • (g.traceForm V).map (H.eval s) := by
  let L := (g.E s).val ⊗ₖ (1 : Matrix n n ℂ)
  let T i := V.J.val.map (J.eval (g.sheetLift i s))
  have e : (g.traceForm V).map (H.eval s) = Lᵀ * OAI.Analysis.MatrixNorm.rowBlockDiagonal T * L := by
    ext ⟨i,u⟩ ⟨j,v⟩
    dsimp only [L]
    rw [crossBlock_gram]
    simp [traceForm, g.trace, T, g.E_val]
  rw [P_val]
  exact (gram_aux (fun i => (V.P (g.sheetLift i s)).val) T V.B.Q V.c.val
    (fun i => h.pol (g.sheetLift i s)) L).trans (congrArg (V.c.val • ·) e.symm)

end EtaleBasis
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
