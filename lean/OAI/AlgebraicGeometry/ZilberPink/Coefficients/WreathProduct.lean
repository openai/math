module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.ActionMatrix

/-!
# Wreath products of matrices in étale induction
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open Matrix FlagGeneration.CurveDetection.CocycleAction

variable {I n m R S : Type} [DecidableEq I] [DecidableEq n] [CommRing R] [CommRing S]

lemma mul_proj [Fintype n] (A : Matrix m n R) (i j : I) (u v) :
    (A * proj n R i) u (j,v) = if j = i then A u v else 0 := by
  simp [mul_apply, proj, one_apply, eq_comm (a := i), ite_and, Finset.sum_ite_irrel]

variable [Fintype n] [Fintype I]

lemma proj_mul_transpose (i j : I) :
    proj n R i * (proj n R j)ᵀ = if i = j then 1 else 0 := by
  rw [proj_mul]
  ext u v
  by_cases h : i = j <;> simp [proj, one_apply, h]

lemma sum_proj :
    (∑ i : I, (proj n R i)ᵀ * proj n R i) = 1 := by
  refine proj_ext (fun j => ?_)
  simp [Matrix.mul_sum, ← Matrix.mul_assoc, proj_mul_transpose]
  rw [Fintype.sum_eq_single j]
  · simp
  · intro i h; simp [Ne.symm h]

variable (σ : Equiv.Perm I) (A : I → GL n R)

/-- Transport the i-th block to the σi-th block by Aᵢ. -/
def wreath : GL (I × n) R where
  val := stack (fun j => (A (σ.symm j)).val * proj n R (σ.symm j))
  inv := stack (fun i => ((A i)⁻¹).val * proj n R (σ i))
  val_inv := proj_ext (fun j => by
    rw [← Matrix.mul_assoc, unpack, Matrix.mul_assoc, unpack, ← Matrix.mul_assoc]
    simp)
  inv_val := proj_ext (fun i => by
    rw [← Matrix.mul_assoc, unpack, Matrix.mul_assoc, unpack, ← Matrix.mul_assoc]
    simp)

lemma wreath_row (i) :
    proj n R (σ i) * (wreath σ A).val = (A i).val * proj n R i := by
  simp [wreath, unpack]

lemma wreath_inv_row (i) :
    proj n R i * ((wreath σ A)⁻¹).val = ((A i)⁻¹).val * proj n R (σ i) :=
  unpack (fun i => ((A i)⁻¹).val * proj n R (σ i)) i

lemma wreath_col (i) :
    (wreath σ A).val * (proj n R i)ᵀ = (proj n R (σ i))ᵀ * (A i).val := by
  apply proj_ext
  rintro j
  obtain ⟨k,rfl⟩ := σ.surjective j
  rw [← Matrix.mul_assoc, wreath_row, Matrix.mul_assoc, proj_mul_transpose,
    ← Matrix.mul_assoc (proj n R (σ k)), proj_mul_transpose]
  by_cases e : k = i <;> simp [e]

open GeneralLinearGroup

lemma map_proj_row {i j : I} {M : Matrix (I × n) (I × n) R} {B : Matrix n n R}
    (f : R →+* S) (h : proj n R j * M = B * proj n R i) :
    proj n S j * M.map f = B.map f * proj n S i := by
  rw [← proj_map f, ← Matrix.map_mul, h, Matrix.map_mul, proj_map]

lemma map_wreath (f : R →+* S) :
    GeneralLinearGroup.map f (wreath σ A) = wreath σ (fun i => GeneralLinearGroup.map f (A i)) := by
  refine Units.ext (proj_ext (fun j => ?_))
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [wreath_row]
  exact map_proj_row f (wreath_row σ A i)

lemma whole_wreath (f : S →+* R)
    (h : ∀ i, ∃ B, GeneralLinearGroup.map f B = A i) :
    ∃ M, GeneralLinearGroup.map f M = wreath σ A := by
  choose B hB using h
  exact ⟨wreath σ B, by rw [map_wreath]; simp only [hB]⟩

lemma continuous_wreath {X : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [IsTopologicalRing R] {p : X → Equiv.Perm I} {F : X → I → GL n R}
    (hp : IsLocallyConstant p) (hf : ∀ i, Continuous (fun x => F x i)) :
    Continuous (fun x => wreath (p x) (F x)) := by
  have c (e : Equiv.Perm I) : Continuous (fun x => wreath e (F x)) := by
    rw [Units.continuous_iff]
    constructor
    · refine continuous_matrix (fun i j => ?_)
      exact ((Units.continuous_iff.mp (hf (e.symm i.1))).1.matrix_mul
        (continuous_const (y := proj n R (e.symm i.1)))).matrix_elem i.2 j
    · refine continuous_matrix (fun i j => ?_)
      exact ((Units.continuous_iff.mp (hf i.1)).2.matrix_mul
        (continuous_const (y := proj n R (e i.1)))).matrix_elem i.2 j
  refine continuous_iff_continuousAt.mpr fun x => (c (p x)).continuousAt.congr ?_
  exact (hp.eventually_eq x).mono fun y hy => by beta_reduce; rw [hy]

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
