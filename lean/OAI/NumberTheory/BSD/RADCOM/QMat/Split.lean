module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Cast
public import OAI.NumberTheory.BSD.RADCOM.QMat.Analysis
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar

/-!
# Real coordinates on quaternionic probe columns

`A.vec` uses columns of a quaternionic matrix as real coordinate vectors.
`(split ι).vec` gives real coordinates via the standard quaternion basis.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.QMat
open scoped Quaternion RealInnerProductSpace

variable {ι κ ν : Type}

def realCol [Finite ι] : (ι → ℝ) →ₗ[ℝ] QCol ι where
  toFun x := ofReal (Matrix.of fun i _ => x i)
  map_add' _ _ := ext fun i _ => by simp
  map_smul' _ _ := ext fun i _ => by simp [Quaternion.coe_mul_eq_smul]

@[simp] theorem realCol_apply [Finite ι] (x : ι → ℝ) (i : ι) (j : Unit) :
    realCol x i j = x i := rfl

def vec [Finite κ] (A : QMat ι κ) : (κ → ℝ) →ₗ[ℝ] QCol ι where
  toFun x := A * realCol x
  map_add' _ _ := by rw [map_add, QMat.mul_add]
  map_smul' _ _ := by rw [map_smul, QMat.mul_smul]; rfl

theorem vec_def [Finite κ] (A : QMat ι κ) (x : κ → ℝ) :
    A.vec x = A * realCol x := rfl

theorem vec_apply [Fintype κ] (A : QMat ι κ) (x : κ → ℝ) (i : ι) :
    A.vec x i () = ∑ j, x j • A i j := by
  rw [vec_def, mul_apply_fintype]
  simp [Quaternion.mul_coe_eq_smul]

theorem vec_single [Finite κ] [DecidableEq κ] (A : QMat ι κ) (i : ι) (j : κ) :
    A.vec (Pi.single j 1) i () = A i j := by
  cases nonempty_fintype κ
  simp [vec_apply, Pi.single_apply]

theorem vec_injective [Finite κ] : Function.Injective (vec (ι := ι) (κ := κ)) := by
  classical
  intro A B h
  exact ext fun i j => by
    rw [← vec_single A i j, ← vec_single B i j, h]

theorem mul_vec [Finite ν] (A : QMat ι κ) (B : QMat κ ν) (x : ν → ℝ) :
    (A * B).vec x = A * B.vec x := QMat.mul_assoc _ _ _

@[simp] theorem one_vec [Finite ι] (x : ι → ℝ) :
    (1 : QMat ι ι).vec x = realCol x := one_mul _

theorem ofReal_vec [Finite ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    (ofReal A).vec x = realCol (A.mulVec x) := by
  exact (ofReal_mul A _).symm

theorem mul_ofReal_vec [Finite κ] [Fintype ν] (A : QMat ι κ)
    (B : Matrix κ ν ℝ) (x : ν → ℝ) :
    (A * ofReal B).vec x = A.vec (B.mulVec x) := by rw [mul_vec, ofReal_vec, vec_def]

open scoped Classical in
def split (ι : Type) [Finite ι] : QMat ι (ι × Fin 4) :=
  ofMatrix (Matrix.of fun i j => if i = j.1 then qb j.2 else 0)

theorem split_apply [Finite ι] [DecidableEq ι] (i : ι) (j : ι × Fin 4) :
    split ι i j = if i = j.1 then qb j.2 else 0 := by
  unfold split
  rw [ofMatrix_apply, Matrix.of_apply]
  split <;> rfl

theorem split_vec_apply [Finite ι] (x : ι × Fin 4 → ℝ) (i : ι) (z : Unit) :
    (split ι).vec x i z = ∑ r : Fin 4, x (i, r) • qb r := by
  classical
  cases nonempty_fintype ι
  rw [vec_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [split_apply]

def coord : QCol ι →ₗ[ℝ] (ι × Fin 4 → ℝ) where
  toFun x j := ⟪qb j.2, x j.1 ()⟫
  map_add' _ _ := funext fun _ => by simp [inner_add_right]
  map_smul' _ _ := funext fun _ => by simp [real_inner_smul_right]

theorem coord_apply (x : QCol ι) (j : ι × Fin 4) :
    coord x j = ⟪qb j.2, x j.1 ()⟫ := rfl

@[simp] theorem coord_split_vec [Finite ι] (x : ι × Fin 4 → ℝ) :
    coord ((split ι).vec x) = x := by
  funext j
  rw [coord_apply, split_vec_apply]
  exact qb.orthonormal.inner_right_fintype (fun r => x (j.1, r)) j.2

@[simp] theorem split_vec_coord [Finite ι] (x : QCol ι) :
    (split ι).vec (coord x) = x := by
  apply ext
  rintro i ⟨⟩
  rw [split_vec_apply]
  simpa only [coord_apply, qb.repr_apply_apply] using qb.sum_repr (x i ())

theorem split_vec_injective [Finite ι] : Function.Injective (split ι).vec :=
  Function.LeftInverse.injective coord_split_vec

theorem split_vec_surjective [Finite ι] : Function.Surjective (split ι).vec :=
  Function.RightInverse.surjective split_vec_coord

theorem split_vec_inner [Fintype ι] (x : ι × Fin 4 → ℝ) (y : QCol ι) :
    ⟪(split ι).vec x, y⟫ = x ⬝ᵥ coord y := by
  rw [inner_eq_sum (rows_univ _) (cols_univ _), dotProduct, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, split_vec_apply, sum_inner, real_inner_smul_left, coord_apply]

theorem inner_split_vec_split_vec [Fintype ι] (x y : ι × Fin 4 → ℝ) :
    ⟪(split ι).vec x, (split ι).vec y⟫ = x ⬝ᵥ y := by
  rw [split_vec_inner, coord_split_vec]

theorem norm_sq_split_vec [Fintype ι] (x : ι × Fin 4 → ℝ) :
    ‖(split ι).vec x‖ ^ 2 = x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, inner_split_vec_split_vec]

theorem split_mul_adj [Finite ι] :
    split ι * (split ι).adj = (4 : ℝ) • (1 : QMat ι ι) := by
  classical
  cases nonempty_fintype ι
  apply ext; intro i j
  rw [mul_apply_fintype, Fintype.sum_prod_type_right, smul_apply, one_apply]
  simp only [adj_apply, split_apply, ite_mul]
  by_cases h : i = j
  · subst j
    norm_num [Fin.sum_univ_four, ← Quaternion.coe_mul_eq_smul]
    exact (map_ofNat (algebraMap ℝ ℍ) 4).symm
  · simp [h, Ne.symm h]

theorem coord_select [Finite ι] (f : ι → κ) (x : QCol κ) (p : ι × Fin 4) :
    coord (select f * x) p = coord x (f p.1, p.2) := by
  rw [coord_apply, select_mul_apply]; rfl

theorem select_split_vec [Finite ι] [Finite κ] (f : ι → κ) (x : κ × Fin 4 → ℝ) :
    select f * (split κ).vec x = (split ι).vec (fun p => x (f p.1, p.2)) := by
  exact ext fun i j => by rw [select_mul_apply, split_vec_apply, split_vec_apply]

@[simp] theorem select_vec [Finite ι] [Finite κ] (f : ι → κ) (x : κ → ℝ) :
    (select f).vec x = realCol (x ∘ f) := by
  exact ext fun i j => by rw [vec_def, select_mul_apply]; rfl

theorem split_mul_select [Finite ι] [Finite κ] (f : ι → κ) :
    split ι * select (fun p : ι × Fin 4 => (f p.1, p.2)) = select f * split κ := by
  apply vec_injective
  exact LinearMap.ext fun x => by
    rw [mul_vec, mul_vec, select_split_vec, select_vec, vec_def]
    rfl

theorem split_mul_eq [Finite ι] [Fintype κ] (A : QMat ι κ)
    (M : Matrix (ι × Fin 4) κ ℝ) (h : ∀ x, M.mulVec x = coord (A.vec x)) :
    split ι * ofReal M = A := by
  apply vec_injective
  exact LinearMap.ext fun x => by rw [mul_ofReal_vec, h, split_vec_coord]

end OAI.NumberTheory.BSD.RADCOM.QMat
