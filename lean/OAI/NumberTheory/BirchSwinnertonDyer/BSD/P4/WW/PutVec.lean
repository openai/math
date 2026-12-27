module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Put

/-! # Column/row multilinear syntax against background -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
open scoped _root_.Matrix

variable {L : Type} (x y : WW L) (bg : Option (WW L))
variable {R : Type*} [Semiring R] (v : x.ι → R)

/-- Column given by a vector. -/
def putVec : Matrix (x.onRight bg).ι (bg.getD 1).ι R :=
  ∑ a, v a • x.put bg R a

/-- Row given by a vector. -/
def takeVec : Matrix (bg.getD 1).ι (x.onRight bg).ι R :=
  ∑ a, v a • x.take bg R a

@[simp] lemma transpose_putVec : (x.putVec bg v).transpose = x.takeVec bg v := by
  simp [putVec, takeVec, Matrix.transpose_sum]

@[simp] lemma transpose_takeVec : (x.takeVec bg v).transpose = x.putVec bg v := by
  rw [← transpose_putVec, Matrix.transpose_transpose]

@[simp] lemma putVec_apply (i j) :
    x.putVec bg v (x.pairRight bg i) j = if i.2 = j then v i.1 else 0 := by
  rcases i with ⟨i,k⟩
  by_cases h : k = j <;> simp [putVec, Matrix.sum_apply, h]

@[simp] lemma takeVec_apply (i j) :
    x.takeVec bg v i (x.pairRight bg j) = if i = j.2 then v j.1 else 0 := by
  rw [← transpose_putVec, Matrix.transpose_apply, putVec_apply]
  simp [eq_comm]

@[simp] lemma putVec_none_apply (i j) :
    x.putVec none v i j = v i := by
  change x.putVec none v (x.pairRight none (i,j)) j = _
  rw [putVec_apply, _root_.ite_eq_left rfl]

@[simp] lemma takeVec_none_apply (i j) :
    x.takeVec none v i j = v j := by rw [← transpose_putVec]; exact x.putVec_none_apply ..

@[simp] lemma putVec_some_apply (z : WW L) (i : x.ι × z.ι) (j) :
    x.putVec (some z) v i j = if i.2 = j then v i.1 else 0 :=
  putVec_apply x (some z) v i j

@[simp] lemma takeVec_some_apply (z : WW L) (j : x.ι × z.ι) (i) :
    x.takeVec (some z) v i j = if i = j.2 then v j.1 else 0 :=
  takeVec_apply x (some z) v i j

variable {T : Type*} [Semiring T]

@[simp] lemma map_putVec (f : R →+* T) :
    (x.putVec bg v).map f = x.putVec bg (f ∘ v) := by
  ext i j
  obtain ⟨i,rfl⟩ := (x.pairRight bg).surjective i
  by_cases h : i.2 = j <;> simp [h]

@[simp] lemma map_takeVec (f : R →+* T) :
    (x.takeVec bg v).map f = x.takeVec bg (f ∘ v) := by
  rw [← transpose_putVec, Matrix.transpose_map, map_putVec, transpose_putVec]

@[simp] lemma rightMat_putVec (M : Matrix y.ι x.ι R) :
    rightMat x y bg M * x.putVec bg v = y.putVec bg (M *ᵥ v) := by
  ext i j
  obtain ⟨i,rfl⟩ := (y.pairRight bg).surjective i
  rw [Matrix.mul_apply, ← (x.pairRight bg).sum_comp]
  simp only [Fintype.sum_prod_type, rightMat_apply, putVec_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true]
  by_cases h : i.2 = j <;> simp [h, Matrix.mulVec, dotProduct]

@[simp] lemma takeVec_rightMat (M : Matrix x.ι y.ι R) :
    x.takeVec bg v * rightMat y x bg M = y.takeVec bg (v ᵥ* M) := by
  ext i j
  obtain ⟨j,rfl⟩ := (y.pairRight bg).surjective j
  rw [Matrix.mul_apply, ← (x.pairRight bg).sum_comp]
  simp only [Fintype.sum_prod_type, rightMat_apply, takeVec_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true]
  by_cases h : i = j.2 <;> simp [h, Matrix.vecMul, dotProduct]

@[simp] lemma takeVec_putVec (w : x.ι → R) :
    x.takeVec bg v * x.putVec bg w = dotProduct v w • 1 := by
  ext i j
  rw [Matrix.mul_apply, ← (x.pairRight bg).sum_comp]
  simp only [Fintype.sum_prod_type, takeVec_apply, putVec_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true]
  by_cases h : i = j <;> simp [h, dotProduct]

@[simp] lemma take_putVec (a) :
    x.take bg R a * x.putVec bg v = v a • 1 := by
  ext i j
  by_cases h : i = j <;> simp [h]

@[simp] lemma takeVec_put (a) :
    x.takeVec bg v * x.put bg R a = v a • 1 := by
  ext i j
  by_cases h : i = j <;> simp [h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
