module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.LieFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action

/-!
# Lie frames under change of pool
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common _root_.CategoryTheory CategoryTheory Log Lambda

open Module
open scoped ComplexConjugate _root_.Matrix

variable {C : Context} (P Q : Pool C)
variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

lemma finLie_shiftJ (p : Nat.Primes) (v) :
    (P.finLie M p).col v ≫ (P.shiftJ Q M.primary).hom.toFinite p =
      (Q.finLie M p).col v := by
  rw [finLie_col, finLie_col, jetJ_shiftJ]

lemma cCol_projJ (v : Y.Lie) (x : M.shape → ℂ) (hx : M.per x = Y.lieExtend ℂ v) :
    P.cCol M.primary x ≫ (P.projJ M.primary).real = (P.archLie M).col v := by
  refine (P.archLie M).row_ext fun l => ?_
  rw [Columns.col_row,Category.assoc,projJ_archLie_row,cCol,
    pathCol_period P M _ l (l v • 1)]
  · rw [← thetaMap_apply, map_rat_smul, map_one]; rfl
  · intro γ
    change l v • (1 : ℂ) = Y.lieDualOver ℂ l (M.per x)
    rw [hx, GS.lieDualOver_lieExtend, Algebra.smul_def, mul_one]

lemma even_lift (v : Y.Lie) :
    ∃ x : M.shape → ℂ, M.cof.conj.castInt ℂ *ᵥ x = (fun i => conj (x i)) ∧
      M.per x = Y.lieExtend ℂ v := by
  obtain ⟨x,hx⟩ := M.per_surjective (Y.lieExtend ℂ v)
  let σ := M.cof.conj.castInt ℂ
  have sq : σ * σ = 1 := by simp [σ, ← Matrix.castInt_mul]
  let y := σ *ᵥ (fun i => conj (x i))
  have hy : M.per y = Y.lieExtend ℂ v :=
    (M.per_conj x).trans (by rw [hx, GS.smul_lieExtend])
  refine ⟨(2⁻¹ : ℂ) • (x + y), ?_, ?_⟩
  · have e i : conj (y i) = (σ *ᵥ x) i := by
      simp [y, Matrix.mulVec,dotProduct,σ]
    have yy : σ *ᵥ y = (fun i => conj (x i)) := by
      unfold y
      rw [Matrix.mulVec_mulVec,sq,Matrix.one_mulVec]
      rfl
    rw [Matrix.mulVec_smul,Matrix.mulVec_add,yy]
    funext i
    simp [e,add_comm,σ,map_ofNat]
  · rw [map_smul,map_add,hx,hy,← two_smul ℂ,smul_smul, inv_mul_cancel₀ (by norm_num),one_smul]

lemma archLie_shiftJ (v) :
    (P.archLie M).col v ≫ (P.shiftJ Q M.primary).hom.toReal =
      (Q.archLie M).col v := by
  obtain ⟨x,u,h⟩ := even_lift M v
  rw [← cCol_projJ _ _ _ x h,Category.assoc]
  change _ ≫ (P.projJ M.primary).rational.toReal ≫ _ = _
  rw [← Proj.Hom.toReal_comp,projJ_shiftJ,Proj.Hom.toReal_comp,
    cCol_shiftD_assoc P Q M.primary x u]
  exact Q.cCol_projJ M v x h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
