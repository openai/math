module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.Module.BigOperators

/-!
# Coordinates by columns

`Columns K V S X` exhibits X as "V ⊗ S": split by columns S→X indexed by
vectors of V and rows X→S indexed by covectors. For finite-dimensional V.
We ask for a spanning decomposition at some finite small-indexed basis.

Also: in Raw over an algebra over a field, use categorical linearity over
that field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory Module

section RawLinear

variable {R K : Type*} [Ring R] [Field K] [Algebra K R]

section

local instance (X Y : Raw R) : SMul K (X ⟶ Y) :=
  ⟨fun k f => Raw.hom (k • f.matrix)
    (by rw [Matrix.smul_mul, f.right_matrix])
    (by rw [Matrix.mul_smul, f.left_matrix])⟩

/-- Linearity for Raw over an algebra over a field. -/
instance : Linear K (Raw R) where
  homModule X Y := Function.Injective.module K
    ({ toFun := Proj.Hom.matrix
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : (X ⟶ Y) →+ Matrix Y.shape X.shape R)
    (fun _ _ => Proj.Hom.ext_matrix)
    (fun _ _ => rfl)
  smul_comp _ _ _ k f g := Proj.Hom.ext_matrix (Matrix.mul_smul g.matrix k f.matrix)
  comp_smul _ _ _ f k g := Proj.Hom.ext_matrix (Matrix.smul_mul k g.matrix f.matrix)

end

@[simp] lemma Proj.Hom.matrix_smul {X Y : Raw R} (k : K) (f : X ⟶ Y) :
    (k • f).matrix = k • f.matrix := rfl

end RawLinear

structure Columns (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    {C : Type*} [Category* C] [Preadditive C] [Linear K C] (S X : C) where
  col : V → (S ⟶ X)
  row : Dual K V → (X ⟶ S)
  col_row v u : col v ≫ row u = u v • 𝟙 S
  span : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K V),
    ∑ i, row (b.coord i) ≫ col (b i) = 𝟙 X

namespace Columns

attribute [reassoc (attr := simp)] col_row

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    {S X : C} (B : Columns K V S X)

lemma col_ext {Y : C} {f g : X ⟶ Y} (h : ∀ v, B.col v ≫ f = B.col v ≫ g) :
    f = g := by
  obtain ⟨ι,_,b,t⟩ := B.span
  rw [← Category.id_comp f, ← Category.id_comp g, ← t]
  simp only [Preadditive.sum_comp, Category.assoc, h]

lemma row_ext {Y : C} {f g : Y ⟶ X} (h : ∀ u, f ≫ B.row u = g ≫ B.row u) :
    f = g := by
  obtain ⟨ι,_,b,t⟩ := B.span
  rw [← Category.comp_id f, ← Category.comp_id g, ← t]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

@[simp] lemma col_add (v w : V) : B.col (v+w) = B.col v + B.col w :=
  B.row_ext fun _ => by simp [add_smul]
@[simp] lemma col_smul (k : K) (v : V) : B.col (k • v) = k • B.col v :=
  B.row_ext fun _ => by simp [smul_smul]
@[simp] lemma row_add (u v : Dual K V) : B.row (u+v) = B.row u + B.row v :=
  B.col_ext fun _ => by simp [add_smul]
@[simp] lemma row_smul (k : K) (u : Dual K V) : B.row (k • u) = k • B.row u :=
  B.col_ext fun _ => by simp [smul_smul]

def colLinear : V →ₗ[K] (S ⟶ X) where
  toFun := B.col
  map_add' := B.col_add
  map_smul' := B.col_smul

def rowLinear : Dual K V →ₗ[K] (X ⟶ S) where
  toFun := B.row
  map_add' := B.row_add
  map_smul' := B.row_smul

@[simp] lemma colLinear_apply (v) : B.colLinear v = B.col v := rfl
@[simp] lemma rowLinear_apply (u) : B.rowLinear u = B.row u := rfl

@[simp] lemma col_zero : B.col 0 = 0 := map_zero B.colLinear
@[simp] lemma row_zero : B.row 0 = 0 := map_zero B.rowLinear

lemma col_sum {ι : Type*} (s : Finset ι) (v : ι → V) :
    B.col (∑ i ∈ s, v i) = ∑ i ∈ s, B.col (v i) :=
  map_sum B.colLinear ..

lemma row_sum {ι : Type*} (s : Finset ι) (v : ι → Dual K V) :
    B.row (∑ i ∈ s, v i) = ∑ i ∈ s, B.row (v i) :=
  map_sum B.rowLinear ..

section Basis
variable {ι : Type*} [Fintype ι] (b : Basis ι K V)

lemma sum_col (v) : ∑ i, b.repr v i • B.col (b i) = B.col v := by
  simp_rw [← col_smul]
  rw [← col_sum, b.sum_repr]

lemma total : ∑ i, B.row (b.coord i) ≫ B.col (b i) = 𝟙 X := by
  apply B.col_ext
  intro v
  simp only [Preadditive.comp_sum, col_row_assoc, Linear.smul_comp, Category.id_comp,
    Category.comp_id, Basis.coord_apply]
  exact B.sum_col b v

lemma sum_row (u) : ∑ i, u (b i) • B.row (b.coord i) = B.row u := by
  conv => rhs; rw [← Category.id_comp (B.row u), ← B.total b]
  simp only [Preadditive.sum_comp, Category.assoc, col_row, Linear.comp_smul,
    Category.comp_id]

lemma col_basis_ext {Y : C} {f g : X ⟶ Y}
    (h : ∀ i, B.col (b i) ≫ f = B.col (b i) ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← B.total b]
  simp only [Preadditive.sum_comp, Category.assoc, h]

lemma row_basis_ext {Y : C} {f g : Y ⟶ X}
    (h : ∀ i, f ≫ B.row (b.coord i) = g ≫ B.row (b.coord i)) :
    f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← B.total b]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

end Basis

lemma ext {B B' : Columns K V S X}
    (h : ∀ v, B.col v = B'.col v) : B = B' := by
  have h' (u) : B.row u = B'.row u :=
    B.col_ext fun v => by rw [B.col_row, h, B'.col_row]
  cases B; cases B'; congr
  · exact funext h
  · exact funext h'

section Universal
variable {Y : C}

lemma exists_desc (f : V →ₗ[K] S ⟶ Y) :
    ∃ g, ∀ v, B.col v ≫ g = f v := by
  obtain ⟨ι,_,b,_⟩ := B.span
  refine ⟨∑ i, B.row (b.coord i) ≫ f (b i), fun v => ?_⟩
  simp only [Preadditive.comp_sum, col_row_assoc, Linear.smul_comp, Category.id_comp,
    Basis.coord_apply, ← f.map_smul, ← map_sum, b.sum_repr]

def desc (f : V →ₗ[K] S ⟶ Y) : X ⟶ Y :=
  (B.exists_desc f).choose

@[reassoc (attr := simp)] lemma col_desc (v) (f : V →ₗ[K] S ⟶ Y) :
    B.col v ≫ B.desc f = f v :=
  (B.exists_desc f).choose_spec v

lemma exists_lift (f : Dual K V →ₗ[K] Y ⟶ S) :
    ∃ g, ∀ u, g ≫ B.row u = f u := by
  classical
  obtain ⟨ι,_,b,_⟩ := B.span
  refine ⟨∑ i, f (b.coord i) ≫ B.col (b i), fun u => ?_⟩
  simp only [Preadditive.sum_comp, Category.assoc, col_row, Linear.comp_smul,
    Category.comp_id, ← f.map_smul, ← map_sum]
  congr 1
  apply b.ext
  intro j
  simp

def lift (f : Dual K V →ₗ[K] Y ⟶ S) : Y ⟶ X :=
  (B.exists_lift f).choose

@[reassoc (attr := simp)] lemma lift_row (f : Dual K V →ₗ[K] Y ⟶ S) (u) :
    B.lift f ≫ B.row u = f u :=
  (B.exists_lift f).choose_spec u

end Universal

section Map

variable {W U : Type*} [AddCommGroup W] [AddCommGroup U] [Module K W] [Module K U]
  {T T' Y Z : C} (D : Columns K W T Y) (E : Columns K U T' Z)

/-- Transport both scalar object and vector. -/
def tensor (a : S ⟶ T) (f : V →ₗ[K] W) : X ⟶ Y :=
  B.desc ((Linear.leftComp K Y a).comp (D.colLinear.comp f))

@[reassoc] lemma col_tensor (a : S ⟶ T) (f : V →ₗ[K] W) (v) :
    B.col v ≫ B.tensor D a f = a ≫ D.col (f v) :=
  B.col_desc ..

@[reassoc] lemma tensor_row (a : S ⟶ T) (f : V →ₗ[K] W) (u) :
    B.tensor D a f ≫ D.row u = B.row (f.dualMap u) ≫ a :=
  B.col_ext fun v => by simp [col_tensor_assoc]

lemma tensor_comp (a : S ⟶ T) (b : T ⟶ T') (f : V →ₗ[K] W) (g : W →ₗ[K] U) :
    B.tensor D a f ≫ D.tensor E b g = B.tensor E (a ≫ b) (g.comp f) :=
  B.col_ext fun v => by simp [col_tensor_assoc, col_tensor]

lemma tensor_id : B.tensor B (𝟙 S) .id = 𝟙 X :=
  B.col_ext fun v => by simp [col_tensor]

variable (D' : Columns K W S Y)

/-- Arrow of a linear map. -/
def map (f : V →ₗ[K] W) : X ⟶ Y := B.tensor D' (𝟙 S) f

@[reassoc] lemma col_map (f : V →ₗ[K] W) (v) :
    B.col v ≫ B.map D' f = D'.col (f v) := by
  simp [map, col_tensor]

@[reassoc] lemma map_row (f : V →ₗ[K] W) (u) :
    B.map D' f ≫ D'.row u = B.row (f.dualMap u) := by
  simp [map, tensor_row]

end Map

/-- Applying a linear functor. -/
def push {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (F : C ⥤ D) [F.Additive] [F.Linear K] : Columns K V (F.obj S) (F.obj X) where
  col v := F.map (B.col v)
  row u := F.map (B.row u)
  col_row _ _ := by rw [← F.map_comp, col_row, F.map_smul, F.map_id]
  span := by
    obtain ⟨ι,i,b,h⟩ := B.span
    exact ⟨ι,i,b,by simp only [← F.map_comp, ← F.map_sum, h, F.map_id]⟩

section OfBasis

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (c : ι → (S ⟶ X)) (r : ι → (X ⟶ S))
    (h : ∀ i j, c i ≫ r j = if i = j then 𝟙 S else 0)
    (t : ∑ i, r i ≫ c i = 𝟙 X)

include h t in
def ofBasis : Columns K V S X where
  col v := ∑ i, b.repr v i • c i
  row u := ∑ i, u (b i) • r i
  col_row v u := by
    rw [Preadditive.sum_comp]
    simp [Preadditive.comp_sum, h]
    conv => rhs; rw [← b.sum_repr v]
    rw [map_sum, Finset.sum_smul]
    simp [smul_smul, mul_comm]
  span := ⟨ι,inferInstance,b,by simp [Finsupp.single_apply,t]⟩

@[simp] lemma ofBasis_col (i) : (ofBasis b c r h t).col (b i) = c i := by
  simp [ofBasis, Finsupp.single_apply]

@[simp] lemma ofBasis_row (i) : (ofBasis b c r h t).row (b.coord i) = r i := by
  simp [ofBasis]

end OfBasis
end Columns
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
