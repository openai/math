module
public import OAI.NumberTheory.BSD.AG.Rel.Bilinear

/-!
# Matrices and lines

Behavior in the Picard group of the quadratic line expressions `mat`,
under addition and integer linear substitutions. We characterize the
expression for symmetric A by

* polarization (addition formula),
* value along all rays.

The combination avoids dividing by 2 or ambiguity by torsion.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


open Pic (cl)
open scoped Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℤ}

theorem mat_neg (A : Matrix ι ι ℤ) (x : Map X (pow ι)) :
    mat (-A) x = -mat A x := map_neg (matHom x) A

theorem mat_sub (A B : Matrix ι ι ℤ) (x : Map X (pow ι)) :
    mat (A-B) x = mat A x - mat B x := map_sub (matHom x) A B

theorem mat_nsmul (n : ℕ) (A : Matrix ι ι ℤ) (x : Map X (pow ι)) :
    mat (n • A) x = n • mat A x := map_nsmul (matHom x) n A

theorem mat_zsmul (n : ℤ) (A : Matrix ι ι ℤ) (x : Map X (pow ι)) :
    mat (n • A) x = n • mat A x := map_zsmul (matHom x) n A

omit [Fintype κ] in
theorem symm_lin (h : A.IsSymm) (B : Matrix ι κ ℤ) :
    (Bᵀ * A * B).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, h.eq,
    Matrix.transpose_transpose, Matrix.mul_assoc]

omit [Fintype ι] in
theorem symm_row (v : ι → ℤ) :
    (Matrix.vecMulVec v v).IsSymm := Matrix.transpose_vecMulVec ..

/-- Characterization of the quadratic expression. -/
structure MatRule (A : Matrix ι ι ℤ) (f : Map X (pow ι) → Pic X.sp) : Prop where
  polar (x y) : f (x + y) = f x + f y + cl (pair x ((Map.lin A).comp y))
  ray (v) (x : Map X M) :
    f ((Map.ray v).comp x) = (v ⬝ᵥ A *ᵥ v) • cl (θ x)

variable {f g : Map X (pow ι) → Pic X.sp}

theorem MatRule.unique (hf : MatRule A f) (hg : MatRule A g)
    (x : Map X (pow ι)) : f x = g x := by
  classical
  let d : Map X (pow ι) →+ Pic X.sp := .mk' (fun z => f z - g z)
    (fun z w => by rw [hf.polar,hg.polar,add_sub_add_right_eq_sub,add_sub_add_comm])
  rw [← sub_eq_zero]
  change d x = 0
  rw [Map.eq_sum_ray x,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact sub_eq_zero.mpr ((hf.ray ..).trans (hg.ray ..).symm)

variable [Curve.CubeAPI]

theorem MatRule.add {B : Matrix ι ι ℤ} (hf : MatRule A f) (hg : MatRule B g) :
    MatRule (A+B) (fun x => f x + g x) where
  polar x y := by
    rw [hf.polar, hg.polar, add_add_add_comm, add_add_add_comm (f x),
      Map.lin_add, Map.add_comp, cl_pair_add_right]
  ray v x := by rw [hf.ray,hg.ray,Matrix.add_mulVec,dotProduct_add,add_smul]

theorem MatRule.lin (hf : MatRule A f) (B : Matrix ι κ ℤ) :
    MatRule (Bᵀ * A * B) (fun x => f ((Map.lin B).comp x)) where
  polar x y := by
    rw [(Map.Additive.lin B).comp_add, hf.polar, cl_pair_lin_left,
      Map.lin_mul, Map.lin_mul, Map.comp_assoc, Map.comp_assoc]
  ray v x := by
    rw [← Map.comp_assoc, Map.lin_ray, hf.ray,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]

theorem MatRule.pair_lin (B : Matrix ι ι ℤ) :
    MatRule (X := X) (B + Bᵀ) (fun x => cl (pair x ((Map.lin B).comp x))) where
  polar x y := by
    rw [(Map.Additive.lin B).comp_add, cl_pair_add_left, cl_pair_add_right,
      cl_pair_add_right, Map.lin_add, Map.add_comp, cl_pair_add_right,
      pair_comm y ((Map.lin B).comp x), cl_pair_lin_left]
    rw [add_comm (cl (pair x ((Map.lin Bᵀ).comp y))) (cl (pair y _)), add_add_add_comm]
  ray v x := by
    rw [← Map.comp_assoc, Map.lin_ray, cl_pair_ray_left, ← Map.comp_assoc,
      Map.row_ray, Map.zsmul_comp, Map.id_comp, cl_P_zsmul_right, cl_P_self]
    have : v ⬝ᵥ Bᵀ *ᵥ v = v ⬝ᵥ B *ᵥ v := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [Matrix.add_mulVec, dotProduct_add, this, add_smul, smul_add]

theorem MatRule.row (v : ι → ℤ) :
    MatRule (X := X) (Matrix.vecMulVec v v)
      (fun x => cl (θ ((Map.row v).comp x))) where
  polar x y := by
    rw [(Map.Additive.row v).comp_add, cl_θ_add, ← Map.ray_row,
      Map.comp_assoc, cl_pair_ray_right]
  ray w x := by
    rw [← Map.comp_assoc, Map.row_ray, Map.zsmul_comp, Map.id_comp,
      cl_θ_zsmul, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm w, sq]
    rfl

theorem MatRule.diag [DecidableEq ι] (d : ι → ℤ) :
    MatRule (X := X) (Matrix.diagonal d)
      (fun x => ∑ i, d i • cl (θ ((Map.proj i).comp x))) where
  polar x y := by
    rw [Map.lin_diagonal, pair, map_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Map.Additive.proj i).comp_add, cl_θ_add, smul_add, smul_add,
      ← Map.comp_assoc, Map.proj_pi, Map.zsmul_comp, cl_P_zsmul_right]
  ray v x := by
    rw [dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Map.comp_assoc, Map.proj_ray, Map.zsmul_comp, Map.id_comp,
      cl_θ_zsmul, Matrix.mulVec_diagonal, mul_left_comm, ← sq, mul_smul]

theorem MatRule.for_mat (h : A.IsSymm) :
    MatRule (X := X) A (fun x => cl (mat A x)) := by
  classical
  let B : Matrix ι ι ℤ := Matrix.of (upper A)
  have split : Matrix.diagonal A.diag + (B + Bᵀ) = A := by
    ext i j
    simp only [B, upper, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    rw [ite_eq_right hij,zero_add,h.apply i j]
    rcases lt_or_gt_of_ne ((Fintype.equivFin ι).injective.ne hij) with e|e
    · rw [ite_eq_left e,ite_eq_right (not_lt_of_ge e.le),add_zero]
    · rw [ite_eq_left e,ite_eq_right (not_lt_of_ge e.le),zero_add]
  have res := (MatRule.diag (X := X) A.diag).add (MatRule.pair_lin B)
  rw [split] at res
  simp only [cl_pair_lin_right_expansion] at res
  simp only [mat, map_add, map_sum, map_zsmul]
  exact res

theorem cl_mat_polar (h : A.IsSymm) (x y : Map X (pow ι)) :
    cl (mat A (x+y)) =
    cl (mat A x) + cl (mat A y) + cl (pair x ((Map.lin A).comp y)) :=
  (MatRule.for_mat h).polar x y

theorem cl_mat_ray (h : A.IsSymm) (v : ι → ℤ) (x : Map X M) :
    cl (mat A ((Map.ray v).comp x)) = (v ⬝ᵥ A *ᵥ v) • cl (θ x) :=
  (MatRule.for_mat h).ray v x

theorem cl_mat_lin (h : A.IsSymm) (B : Matrix ι κ ℤ) (x : Map X (pow κ)) :
    cl (mat A ((Map.lin B).comp x)) = cl (mat (Bᵀ * A * B) x) :=
  ((MatRule.for_mat h).lin B).unique (.for_mat (symm_lin h B)) x

theorem cl_θ_row (v : ι → ℤ) (x : Map X (pow ι)) :
    cl (θ ((Map.row v).comp x)) = cl (mat (Matrix.vecMulVec v v) x) :=
  (MatRule.row v).unique (.for_mat (symm_row v)) x

theorem cl_pair_mat (B : Matrix ι ι ℤ) (x : Map X (pow ι)) :
    cl (pair x ((Map.lin B).comp x)) = cl (mat (B + Bᵀ) x) :=
  (MatRule.pair_lin B).unique (.for_mat (Matrix.isSymm_add_transpose_self _)) x

end OAI.NumberTheory.BSD.C11.AuxGeom
