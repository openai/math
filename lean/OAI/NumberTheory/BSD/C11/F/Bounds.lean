module

public import OAI.NumberTheory.BSD.C11.F.Cross
public import OAI.NumberTheory.BSD.C11.F.ColumnLimit
public import OAI.NumberTheory.BSD.AG.Rel.Semi
public import OAI.NumberTheory.BSD.C11.TwoCol
import OAI.NumberTheory.BSD.AG.Pos.Setup
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.VB.Twist
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom
open scoped AuxFast Quaternion Matrix

local notation "Mat" R:max => Matrix (Fin 2) (Fin 2) R

variable {ι : Type}

/-- Prediction as a varying linear functional on scores. -/
abbrev Prediction (ι : Type) := (Fin 2 → ℝ) → (ι → ℍ) → (Score ι →ₗ[ℝ] ℝ)

namespace Prediction

def mixed (L : Double (ι × Fin 2)) : Prediction ι := fun r z => Score.mixed z r L

def surface (ε : ι → ℤ) (A : Mat ℝ) : Prediction ι :=
  fun r z => (r ⬝ᵥ A *ᵥ r) • Score.eval z (fun i => ε i)

variable [Fintype ι]

/-- Bundle bounds for resolution at all columns, via global
generation in every primitive frame. -/
structure Bounds (g : Prediction ι) (V : VB (pow (ι × Fin 2)).sp) : Prop where
  smul (t : ℝ) (r z) : g (t • r) z = g r (t • z)
  cont (z v) : Continuous (fun r => g r z v)
  sandwich : ∃ K : Double ι, ∀ f : Frame2,
    (∃ T U : Double ι, (V.dual.twist (f.pure T U).line).Generated ∧
      ∀ z v, IsScore v →
        Score.test z T v ≤ g f.x z v + Score.test z K v) ∧
    (∃ T U : Double ι, (V.twist (-(f.pure T U).line)).Generated ∧
      ∀ z v, IsScore v →
        g f.x z v - Score.test z K v ≤ Score.test z T v)

/-- The even diagonal form. -/
def diag (a b : ℤ) : Mat ℤ := Matrix.diagonal ![2*a, 2*b]

private lemma posDiag (A : Mat ℝ) (hA : A.IsSymm) :
    ∃ a b : ℤ,
      (-A + (diag a b).map (fun n => (n:ℝ)) - (2:ℝ) • (1 : Mat ℝ)).PosDef ∧
      2 * (a:ℝ) ≤ A 0 0 + 6 := by
  let a := ⌈(A 0 0 + 4) / 2⌉
  let b := ⌈(A 1 1 + (A 0 1)^2 + 3) / 2⌉
  have ha : 0 ≤ 2 * (a:ℝ) - A 0 0 - 4 := by
    linear_combination 2 * Int.le_ceil ((A 0 0 + 4) / 2)
  have hb : 0 ≤ 2 * (b:ℝ) - A 1 1 - (A 0 1)^2 - 3 := by
    linear_combination 2 * Int.le_ceil ((A 1 1 + (A 0 1)^2 + 3) / 2)
  refine ⟨a, b, ?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
    have hd : (diag a b).IsSymm := Matrix.isSymm_diagonal _
    refine ⟨(hA.neg.add (hd.map _)).sub (Matrix.isSymm_one.smul _), fun x hx => ?_⟩
    have hx' : 0 < (x 0)^2 + (x 1)^2 := by
      rw [← Fin.sum_univ_two (fun i => (x i)^2)]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diag, hA.apply 0 1]
    linear_combination hx' + sq_nonneg (x 0 - A 0 1 * x 1) + (x 0)^2 * ha + (x 1)^2 * hb
  · linear_combination 2 * (Int.ceil_lt_add_one ((A 0 0 + 4) / 2)).le

private lemma genDiag [SemiAPI] (V : VB surf.sp) (A : Mat ℝ)
    (h : Semi V A) (f : Frame2) :
    ∃ a b : ℤ,
      ((V.pull (Map.lin f.inv).hom).twist (mat (diag a b) .id)).Generated ∧
      2 * (a:ℝ) ≤ -(f.x ⬝ᵥ A *ᵥ f.x) + 6 := by
  let P : Mat ℝ := f.inv.map (↑)
  let B := Pᵀ * A * P
  have he : B 0 0 = f.x ⬝ᵥ A *ᵥ f.x := by
    unfold B
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  obtain ⟨a,b,hpos,hcost⟩ := posDiag (-B) ((SemiAPI.pull_lin h f.inv).symm.neg)
  rw [neg_neg] at hpos
  refine ⟨a,b, SemiAPI.gen (SemiAPI.twist (SemiAPI.pull_lin h _)
    (FormWith.standard (Matrix.isSymm_diagonal _))) hpos, ?_⟩
  rwa [Matrix.neg_apply, he] at hcost

/-- The even word for the diagonal comparison. -/
private def letter (ε : ι → ℤ) (a : ℤ) : Double ι :=
  a • (.of (fun i => (ε i : ZI)) : Double ι)

omit [Fintype ι] in
private lemma test_letter (ε : ι → ℤ) (a : ℤ) (z v) :
    Score.test z (letter ε a) v = 2 * (a:ℝ) * v z (fun i => ε i) := by
  rw [letter, map_zsmul, LinearMap.smul_apply, Score.test_of_apply, zsmul_eq_mul, ← mul_assoc,
    mul_comm (a:ℝ)]
  simp

private lemma diag_line (ε : ι → ℤ) (f : Frame2) (a b : ℤ) :
    (f.pure (letter ε a) (letter ε b)).line =
      mat (diag a b) (Map.lin (f.mat * (twoCol ε)ᵀ)) := by
  have hc (c : Fin 2) :
      Map.rowZI (colZI (f.mat c) (fun i => (ε i : ZI))) =
        Map.row ((f.mat * (twoCol ε)ᵀ) c) := by
    rw [← Map.rowZI_intCast]
    congr 1
    funext i
    simp [colZI, Matrix.mul_apply, twoCol_apply, mul_ite]
  simp only [Frame2.pure, letter, map_zsmul, Double.col_of, map_add, Double.line_of,
    diag, mat_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Map.proj_lin]
  rw [← f.mat_0, ← f.mat_1, hc, hc]
  rw [mul_comm 2 a, mul_comm 2 b, mul_smul, mul_smul]
  simp only [two_smul]

private lemma surface_gen [SemiAPI] (ε : ι → ℤ) (V : VB surf.sp) (A : Mat ℝ)
    (h : Semi V A) (f : Frame2) :
    ∃ T U : Double ι,
      ((V.pull (Map.lin (twoCol ε)ᵀ).hom).twist (f.pure T U).line).Generated ∧
      ∀ z v, IsScore v →
        Score.test z T v ≤ -(surface ε A f.x z v) + Score.test z (letter ε 3) v := by
  obtain ⟨a,b,hg,hc⟩ := genDiag V A h f
  refine ⟨letter ε a, letter ε b, ?_, fun z v hv => ?_⟩
  · have h' := hg.pull (Map.lin (f.mat * (twoCol ε)ᵀ)).hom
    rwa [VB.twist_pull, ← VB.pull_comp, ← Map.comp_hom, ← Map.lin_mul,
      ← Matrix.mul_assoc, f.inv_mat, Matrix.one_mul, mat_pull, Map.id_comp,
      ← diag_line] at h'
  · rw [test_letter, test_letter, surface, LinearMap.smul_apply, Score.eval_apply]
    refine (mul_le_mul_of_nonneg_right hc (hv.nonneg ..)).trans_eq ?_
    push_cast
    rw [add_mul, neg_mul, smul_eq_mul]
    norm_num

theorem bounds_surface [SemiAPI] (ε : ι → ℤ) (V : VB surf.sp) (A : Mat ℝ)
    (h : Semi V A) :
    (surface ε A).Bounds (V.pull (Map.lin (twoCol ε)ᵀ).hom) where
  smul t r z := by
    rw [surface, surface, Score.eval_smul_left, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_smul, smul_smul, sq, smul_eq_mul, mul_comm (t*t)]
  cont z v := by
    simp only [surface, LinearMap.smul_apply]
    fun_prop
  sandwich := by
    refine ⟨letter ε 3, fun f => ⟨?_, ?_⟩⟩
    · obtain ⟨T,U,hg,hc⟩ := surface_gen ε _ _ (SemiAPI.dual h) f
      rw [VB.dual_pull] at hg
      refine ⟨T,U,hg,fun z v hv => ?_⟩
      refine (hc z v hv).trans_eq ?_
      rw [surface, surface, Matrix.neg_mulVec, dotProduct_neg, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, neg_mul, neg_neg, smul_eq_mul]
    · obtain ⟨T,U,hg,hc⟩ := surface_gen ε V A h f
      refine ⟨-T,-U, ?_, fun z v hv => ?_⟩
      · rwa [Frame2.pure_neg, map_neg, neg_neg]
      · rw [map_neg, LinearMap.neg_apply, ← neg_le_neg_iff, neg_neg, neg_sub, sub_eq_add_neg, add_comm]
        exact hc z v hv

theorem bounds_theta [SemiAPI] (ε : ι → ℤ) (n : ℤ) :
    ∃ g : Prediction ι,
      g.Bounds (n • θ (Map.row ((twoCol ε)ᵀ 0))).vb ∧
      ∀ r z v, g r z v = (n:ℝ) * (r 0)^2 * v z (fun i => ε i) := by
  let B : Mat ℤ := Matrix.diagonal ![n,0]
  have h : Semi (mat B .id).vb (B.map (↑)) :=
    SemiAPI.line (FormWith.standard (Matrix.isSymm_diagonal _))
  have h' := bounds_surface ε _ _ h
  have hB (w : Map (pow (ι × Fin 2)) surf) :
      mat B w = n • θ ((Map.proj 0).comp w) := by
    simp [B, mat_diagonal, Fin.sum_univ_two]
  rw [← Line.pull_vb, mat_pull, Map.id_comp, hB, Map.proj_lin] at h'
  refine ⟨_, h', fun r z v => ?_⟩
  rw [surface, LinearMap.smul_apply, Score.eval_apply, smul_eq_mul]
  refine congrArg (· * _) ?_
  simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma generated_of (u : ι → ZI) :
    (Double.line (.of u)).Generated := by
  rw [Double.line_of]
  have hg := (Curve.pencil _).generated.pull (Map.rowZI u).raw
  rwa [Line.nsmul_pull] at hg

/-- Bounds for mixed words. -/
theorem bounds_mixed [Curve.CubeAPI] (L : Double (ι × Fin 2)) :
    (mixed L).Bounds L.line.vb where
  smul t r z := Score.mixed_smul t z r L
  cont z v := Score.continuous_mixed z L v
  sandwich := by
    obtain ⟨K,h⟩ := Double.majorize (fun S => S.line.Generated)
      (by rw [map_zero]; exact .zero) generated_of
      (fun S T hS hT => by rw [map_add]; exact hS.add hT)
      (fun S T h hS => hS.iso (Pic.cl_eq.mp h).some) L
    refine ⟨K, fun f => ⟨?_, ?_⟩⟩
    · obtain ⟨T,U,hg,hc⟩ := h f 1
      rw [one_smul, map_sub, sub_eq_add_neg, add_comm] at hg
      refine ⟨T,U, hg.vb.iso (VB.isoLineTwist ..).symm,
        fun z v _ => ?_⟩
      rw [hc, one_smul, LinearMap.add_apply, mixed]
    · obtain ⟨T,U,hg,hc⟩ := h f (-1)
      rw [neg_smul, one_smul, sub_neg_eq_add, add_comm, map_add] at hg
      refine ⟨-T,-U, ?_, fun z v _ => ?_⟩
      · rw [Frame2.pure_neg, map_neg, neg_neg]
        exact hg.vb.iso (VB.isoLineTwist ..).symm
      · rw [map_neg, hc, neg_smul, one_smul, neg_add, neg_neg, LinearMap.add_apply,
          LinearMap.neg_apply, sub_eq_add_neg, mixed]

end Prediction
end OAI.NumberTheory.BSD.C11
