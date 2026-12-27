module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import Mathlib.Data.Matrix.Block
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Sigma sums of raw matrices. The operations here are the pointwise
formulas used in controlled batch categories, with entrywise compatibility
by definition. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.Log
variable {R : Type*} [Ring R] {α : Type} [Fintype α] [DecidableEq α]

namespace Raw

@[instance_reducible]
def sum (X : α → Raw R) : Raw R :=
  mk (Shape.sigma (fun i => (X i).shape))
    (Matrix.blockDiagonal' (fun i => (X i).proj))
    (by erw [← Matrix.blockDiagonal'_mul]; simp)

variable {X Y Z : α → Raw R} {U V : Raw R}

theorem sum_proj : (sum X).proj = Matrix.blockDiagonal' (fun i => (X i).proj) := rfl

def sumMap (f : ∀ i, X i ⟶ Y i) : sum X ⟶ sum Y :=
  hom (Matrix.blockDiagonal' (fun i => (f i).matrix))
    (by rw [sum_proj]; erw [← Matrix.blockDiagonal'_mul]; simp)
    (by rw [sum_proj]; erw [← Matrix.blockDiagonal'_mul]; simp)

theorem sumMap_matrix (f : ∀ i, X i ⟶ Y i) :
    (sumMap f).matrix = Matrix.blockDiagonal' (fun i => (f i).matrix) := rfl

@[simp] theorem sumMap_id : sumMap (fun i => 𝟙 (X i)) = 𝟙 _ := rfl

theorem sumMap_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    sumMap (fun i => f i ≫ g i) = sumMap f ≫ sumMap g :=
  Proj.Hom.ext_matrix (Matrix.blockDiagonal'_mul (fun i => (g i).matrix) (fun i => (f i).matrix))

def sumIso (e : ∀ i, X i ≅ Y i) : sum X ≅ sum Y where
  hom := sumMap (fun i => (e i).hom)
  inv := sumMap (fun i => (e i).inv)
  hom_inv_id := by rw [← sumMap_comp]; simp
  inv_hom_id := by rw [← sumMap_comp]; simp

@[instance_reducible]
def sumFunctor (α : Type) [Fintype α] [DecidableEq α] (R : Type*) [Ring R] :
    (α → Raw R) ⥤ Raw R where
  obj := sum
  map f := sumMap f
  map_id _ := rfl
  map_comp f g := sumMap_comp f g

theorem mul_diag {m n : α → Type} [∀ i, Fintype (m i)] {q : Type}
    (a : Matrix q (Σ i, m i) R) (b : ∀ i, Matrix (m i) (n i) R)
    (x i y) :
    (a * Matrix.blockDiagonal' b) x ⟨i,y⟩ = ∑ z, a x ⟨i,z⟩ * b i z y := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro j _ h
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · simp

theorem diag_mul {m n : α → Type} [∀ i, Fintype (n i)] {q : Type}
    (a : ∀ i, Matrix (m i) (n i) R) (b : Matrix (Σ i, n i) q R)
    (i x y) :
    (Matrix.blockDiagonal' a * b) ⟨i,x⟩ y = ∑ z, a i x z * b ⟨i,z⟩ y := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro j _ h
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]
  · simp

def sumDesc (f : ∀ i, X i ⟶ V) : sum X ⟶ V :=
  hom (Matrix.of fun x y => (f y.1).matrix x y.2) (by
    rw [sum_proj]
    ext x ⟨i,y⟩
    erw [mul_diag]
    exact congrArg (· x y) (f i).right_matrix) (by
    ext x ⟨i,y⟩
    exact congrArg (· x y) (f i).left_matrix)

def sumLift (f : ∀ i, U ⟶ X i) : U ⟶ sum X :=
  hom (Matrix.of fun x y => (f x.1).matrix x.2 y) (by
    ext ⟨i,x⟩ y
    exact congrArg (· x y) (f i).right_matrix) (by
    rw [sum_proj]
    ext ⟨i,x⟩ y
    erw [diag_mul]
    exact congrArg (· x y) (f i).left_matrix)

def sumIncl (X : α → Raw R) (i : α) : X i ⟶ sum X :=
  hom (Matrix.of fun x y => (sum X).proj x ⟨i,y⟩) (by
    ext x y
    have h := congrArg (fun m => m x ⟨i,y⟩) (sum X).proj_idem
    rw [sum_proj] at h
    exact (mul_diag ..).symm.trans h) (by
    ext x y
    exact congrArg (· x ⟨i,y⟩) (sum X).proj_idem)

def sumProj (X : α → Raw R) (i : α) : sum X ⟶ X i :=
  hom (Matrix.of fun x y => (sum X).proj ⟨i,x⟩ y) (by
    ext x y
    exact congrArg (· ⟨i,x⟩ y) (sum X).proj_idem) (by
    ext x y
    have h := congrArg (fun m => m ⟨i,x⟩ y) (sum X).proj_idem
    rw [sum_proj] at h
    exact (diag_mul ..).symm.trans h)

@[simp] theorem sumIncl_matrix (i x y) :
    (sumIncl X i).matrix x y = (sum X).proj x ⟨i,y⟩ := rfl
@[simp] theorem sumProj_matrix (i x y) :
    (sumProj X i).matrix x y = (sum X).proj ⟨i,x⟩ y := rfl
@[simp] theorem sumDesc_matrix (f : ∀ i, X i ⟶ V) (x i y) :
    (sumDesc f).matrix x ⟨i,y⟩ = (f i).matrix x y := rfl
@[simp] theorem sumLift_matrix (f : ∀ i, U ⟶ X i) (i x y) :
    (sumLift f).matrix ⟨i,x⟩ y = (f i).matrix x y := rfl

theorem sumIncl_comp_matrix (f : sum X ⟶ V) (i x y) :
    (sumIncl X i ≫ f).matrix x y = f.matrix x ⟨i,y⟩ :=
  congrArg (· x ⟨i,y⟩) f.right_matrix

theorem comp_sumProj_matrix (f : U ⟶ sum X) (i x y) :
    (f ≫ sumProj X i).matrix x y = f.matrix ⟨i,x⟩ y :=
  congrArg (· ⟨i,x⟩ y) f.left_matrix

@[reassoc (attr := simp)] theorem sumIncl_desc (f : ∀ i, X i ⟶ V) (i) :
    sumIncl X i ≫ sumDesc f = f i :=
  Proj.Hom.ext_matrix (Matrix.ext fun x y => sumIncl_comp_matrix (sumDesc f) i x y)

@[reassoc (attr := simp)] theorem lift_sumProj (f : ∀ i, U ⟶ X i) (i) :
    sumLift f ≫ sumProj X i = f i :=
  Proj.Hom.ext_matrix (Matrix.ext fun x y => comp_sumProj_matrix (sumLift f) i x y)

theorem sumIncl_ext {f g : sum X ⟶ V}
    (h : ∀ i, sumIncl X i ≫ f = sumIncl X i ≫ g) : f = g := by
  apply Proj.Hom.ext_matrix
  ext x ⟨i,y⟩
  erw [← sumIncl_comp_matrix, ← sumIncl_comp_matrix g, h]

theorem sumProj_ext {f g : U ⟶ sum X}
    (h : ∀ i, f ≫ sumProj X i = g ≫ sumProj X i) : f = g := by
  apply Proj.Hom.ext_matrix
  ext ⟨i,x⟩ y
  erw [← comp_sumProj_matrix, ← comp_sumProj_matrix g, h]

@[reassoc (attr := simp)] theorem sumIncl_proj (i) :
    sumIncl X i ≫ sumProj X i = 𝟙 _ := by
  apply Proj.Hom.ext_matrix
  ext x y
  rw [sumIncl_comp_matrix, sumProj_matrix, sum_proj]
  exact Matrix.blockDiagonal'_apply_eq ..

@[reassoc (attr := simp)] theorem sumIncl_proj_ne {i j} (h : i ≠ j) :
    sumIncl X i ≫ sumProj X j = 0 := by
  apply Proj.Hom.ext_matrix
  ext x y
  rw [sumIncl_comp_matrix, sumProj_matrix, sum_proj]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)

@[reassoc] theorem sumIncl_map_proj (f : ∀ i, X i ⟶ Y i) (i) :
    sumIncl X i ≫ sumMap f ≫ sumProj Y i = f i := by
  apply Proj.Hom.ext_matrix
  ext x y
  rw [sumIncl_comp_matrix, comp_sumProj_matrix, sumMap_matrix]
  exact Matrix.blockDiagonal'_apply_eq ..

@[reassoc] theorem sumIncl_map_proj_ne (f : ∀ i, X i ⟶ Y i) {i j} (h : i ≠ j) :
    sumIncl X i ≫ sumMap f ≫ sumProj Y j = 0 := by
  apply Proj.Hom.ext_matrix
  ext x y
  rw [sumIncl_comp_matrix, comp_sumProj_matrix, sumMap_matrix]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)

@[reassoc (attr := simp)] theorem sumIncl_map (f : ∀ i, X i ⟶ Y i) (i) :
    sumIncl X i ≫ sumMap f = f i ≫ sumIncl Y i := by
  apply sumProj_ext
  intro j
  by_cases h : i = j
  · subst j; simp [sumIncl_map_proj]
  · simp [sumIncl_map_proj_ne f h, sumIncl_proj_ne h]

@[reassoc (attr := simp)] theorem map_sumProj (f : ∀ i, X i ⟶ Y i) (j) :
    sumMap f ≫ sumProj Y j = sumProj X j ≫ f j := by
  apply sumIncl_ext
  intro i
  rw [sumIncl_map_assoc]
  by_cases h : i = j
  · subst j; simp
  · simp [sumIncl_proj_ne h, sumIncl_proj_ne_assoc h]

theorem sumMap_add (f g : ∀ i, X i ⟶ Y i) :
    sumMap (fun i => f i + g i) = sumMap f + sumMap g :=
  sumIncl_ext (by simp)

theorem sum_total (X : α → Raw R) :
    ∑ i, sumProj X i ≫ sumIncl X i = 𝟙 (sum X) := by
  apply sumIncl_ext
  intro i
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

@[instance_reducible]
def sumBicone (X : α → Raw R) : Bicone X where
  pt := sum X
  π := sumProj X
  ι := sumIncl X
  ι_π i j := by
    split <;> rename_i h
    · subst j; simp
    · exact sumIncl_proj_ne h

def sumIsBilimit (X : α → Raw R) : (sumBicone X).IsBilimit :=
  isBilimitOfTotal _ (sum_total X)

variable {S : Subring R}

omit [Fintype α] in theorem diag_mem {m n : α → Type} {a : ∀ i, Matrix (m i) (n i) R}
    (h : ∀ i x y, a i x y ∈ S) : ∀ x y, Matrix.blockDiagonal' a x y ∈ S := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j; rw [Matrix.blockDiagonal'_apply_eq]; exact h ..
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ e]; exact S.zero_mem

theorem sum_over (h : ∀ i, (X i).over S) : (sum X).over S :=
  diag_mem h

theorem sumMap_over {f : ∀ i, X i ⟶ Y i} (h : ∀ i, (f i).over S) : (sumMap f).over S :=
  diag_mem h

theorem sumIncl_over (h : ∀ i, (X i).over S) (i) : (sumIncl X i).over S :=
  fun x y => sum_over h x ⟨i,y⟩

theorem sumProj_over (h : ∀ i, (X i).over S) (i) : (sumProj X i).over S :=
  fun x y => sum_over h ⟨i,x⟩ y

theorem sumDesc_over {f : ∀ i, X i ⟶ V} (h : ∀ i, (f i).over S) : (sumDesc f).over S :=
  fun x y => h _ x y.2

theorem sumLift_over {f : ∀ i, U ⟶ X i} (h : ∀ i, (f i).over S) : (sumLift f).over S :=
  fun x y => h _ x.2 y

end Raw

namespace RawOver
variable {S : Subring R} {X Y : α → RawOver S} {U V : RawOver S}

@[instance_reducible] def sum (X : α → RawOver S) : RawOver S :=
  lift (Raw.sum (fun i => (X i).raw)) (Raw.sum_over (fun i => (X i).raw_over))

def sumMap (f : ∀ i, X i ⟶ Y i) : sum X ⟶ sum Y :=
  liftHom (Raw.sumMap (fun i => (f i).raw)) (Raw.sumMap_over (fun i => (f i).raw_over))

def sumIncl (X : α → RawOver S) (i) : X i ⟶ sum X :=
  liftHom (Raw.sumIncl (fun j => (X j).raw) i) (Raw.sumIncl_over (fun j => (X j).raw_over) i)

def sumProj (X : α → RawOver S) (i) : sum X ⟶ X i :=
  liftHom (Raw.sumProj (fun j => (X j).raw) i) (Raw.sumProj_over (fun j => (X j).raw_over) i)

def sumDesc (f : ∀ i, X i ⟶ V) : sum X ⟶ V :=
  liftHom (Raw.sumDesc (fun i => (f i).raw)) (Raw.sumDesc_over (fun i => (f i).raw_over))

def sumLift (f : ∀ i, U ⟶ X i) : U ⟶ sum X :=
  liftHom (Raw.sumLift (fun i => (f i).raw)) (Raw.sumLift_over (fun i => (f i).raw_over))

theorem sum_total (X : α → RawOver S) :
    ∑ i, sumProj X i ≫ sumIncl X i = 𝟙 (sum X) := by
  apply (forget S).map_injective
  rw [Functor.map_sum]
  exact Raw.sum_total (fun i => (X i).raw)

@[simp] theorem sumIncl_raw (X : α → RawOver S) (i) :
    (sumIncl X i).raw = Raw.sumIncl (fun j => (X j).raw) i := rfl
@[simp] theorem sumProj_raw (X : α → RawOver S) (i) :
    (sumProj X i).raw = Raw.sumProj (fun j => (X j).raw) i := rfl
@[simp] theorem sumMap_raw (f : ∀ i, X i ⟶ Y i) :
    (sumMap f).raw = Raw.sumMap (fun i => (f i).raw) := rfl
@[simp] theorem sumLift_raw (f : ∀ i, U ⟶ X i) :
    (sumLift f).raw = Raw.sumLift (fun i => (f i).raw) := rfl
@[simp] theorem sumDesc_raw (f : ∀ i, X i ⟶ V) :
    (sumDesc f).raw = Raw.sumDesc (fun i => (f i).raw) := rfl

@[instance_reducible]
def sumBicone (X : α → RawOver S) : Bicone X where
  pt := sum X
  π := sumProj X
  ι := sumIncl X
  ι_π i j := by
    split <;> rename_i h
    · subst j; exact Proj.Hom.raw_ext (Raw.sumIncl_proj (X := fun i => (X i).raw) _)
    · exact Proj.Hom.raw_ext (Raw.sumIncl_proj_ne (X := fun i => (X i).raw) h)

def sumIsBilimit (X : α → RawOver S) : (sumBicone X).IsBilimit :=
  isBilimitOfTotal _ (sum_total X)

end RawOver
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
