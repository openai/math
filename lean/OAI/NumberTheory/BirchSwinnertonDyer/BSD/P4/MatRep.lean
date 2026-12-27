module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Continuous representations in coordinates

Common API for matrix coefficients (`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep`). `toCRep` and
`IsEquivariant.hom` convert between coordinate and vector-space presentations.
`res`, `map`, `triv`, `sum`, `dual`, `tensor` are standard operations;
`res` commutes definitionally with the others.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.Common CategoryTheory
open scoped Matrix Kronecker

/-- A continuous representation given by matrices, acting on columns. -/
structure MatRep (R G ι : Type) [CommRing R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] where
  act : G →* Matrix ι ι R
  continuous_act : Continuous act

namespace MatRep

variable {R S G H ι κ ν : Type} [CommRing R] [TopologicalSpace R]
  [CommRing S] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  (X : MatRep R G ι) (Y : MatRep R G κ) (Z : MatRep R G ν)

@[ext] lemma ext {X X' : MatRep R G ι} (h : ∀ g, X.act g = X'.act g) : X = X' := by
  have := MonoidHom.ext h
  cases X; cases X'
  congr

lemma isUnit_act (g : G) : IsUnit (X.act g) := (Group.isUnit g).map X.act

lemma inv_act (g : G) : (X.act g)⁻¹ = X.act g⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])

/-- Equivariance condition on a matrix. -/
def IsEquivariant (f : Matrix κ ι R) : Prop :=
  ∀ g, Y.act g * f = f * X.act g

namespace IsEquivariant

lemma one : X.IsEquivariant X 1 := fun g => by rw [Matrix.mul_one, Matrix.one_mul]

lemma zero : X.IsEquivariant Y 0 := fun _ => by rw [Matrix.mul_zero, Matrix.zero_mul]

variable {X Y Z} {f f' : Matrix κ ι R}

lemma mul {f₂ : Matrix ν κ R} (hf₂ : Y.IsEquivariant Z f₂) (hf : X.IsEquivariant Y f) :
    X.IsEquivariant Z (f₂ * f) := fun g => by
  rw [← Matrix.mul_assoc, hf₂, Matrix.mul_assoc, hf, Matrix.mul_assoc]

lemma add (hf : X.IsEquivariant Y f) (hf' : X.IsEquivariant Y f') :
    X.IsEquivariant Y (f + f') := fun _ => by
  rw [Matrix.mul_add, hf, hf', Matrix.add_mul]

lemma neg (hf : X.IsEquivariant Y f) : X.IsEquivariant Y (-f) := fun _ => by
  rw [Matrix.mul_neg, hf, Matrix.neg_mul]

lemma sub (hf : X.IsEquivariant Y f) (hf' : X.IsEquivariant Y f') :
    X.IsEquivariant Y (f - f') := (sub_eq_add_neg f f').symm ▸ hf.add hf'.neg

lemma smul (hf : X.IsEquivariant Y f) (r : R) :
    X.IsEquivariant Y (r • f) := fun _ => by rw [Matrix.mul_smul, hf, Matrix.smul_mul]

end IsEquivariant

section ToCRep
variable [IsTopologicalRing R]

/-- Underlying continuous representation on `ι → R`. -/
abbrev toCRep : CRep R G :=
  CRep.of
    { toFun g := (X.act g).mulVecLin
      map_one' := by rw [map_one, Matrix.mulVecLin_one]; rfl
      map_mul' g h := by rw [map_mul, Matrix.mulVecLin_mul]; rfl }
    ((X.continuous_act.comp continuous_fst).matrix_mulVec continuous_snd)

lemma toCRep_ρ_apply (g : G) (x : ι → R) : X.toCRep.ρ g x = X.act g *ᵥ x := rfl

variable {X Y}

/-- Morphism corresponding to an equivariant matrix. -/
def IsEquivariant.hom {f : Matrix κ ι R} (hf : X.IsEquivariant Y f) :
    X.toCRep ⟶ Y.toCRep where
  hom := f.mulVecLin
  comm g x := by
    change f *ᵥ X.act g *ᵥ x = Y.act g *ᵥ f *ᵥ x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hf]
  cont := continuous_const.matrix_mulVec continuous_id'

lemma IsEquivariant.hom_apply {f : Matrix κ ι R} (hf : X.IsEquivariant Y f) (x : ι → R) :
    hf.hom x = f *ᵥ x := rfl

/-- Matrix of a morphism. -/
def matrix (f : X.toCRep ⟶ Y.toCRep) : Matrix κ ι R := Matrix.toLin'.symm f.hom

lemma mulVec_matrix (f : X.toCRep ⟶ Y.toCRep) (x : ι → R) :
    matrix f *ᵥ x = f x := DFunLike.congr_fun (Matrix.toLin'.apply_symm_apply _) _

lemma isEquivariant_matrix (f : X.toCRep ⟶ Y.toCRep) :
    X.IsEquivariant Y (matrix f) := fun g => by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, mulVec_matrix, mulVec_matrix]
  exact (f.comm g x).symm

lemma matrix_hom {A : Matrix κ ι R} (hA : X.IsEquivariant Y A) :
    matrix hA.hom = A := Matrix.toLin'.symm_apply_apply A

lemma hom_matrix (f : X.toCRep ⟶ Y.toCRep) :
    (isEquivariant_matrix f).hom = f := CRep.hom_ext fun x => mulVec_matrix f x

end ToCRep

/-- Pull back the action. -/
def res (ρ : H →ₜ* G) : MatRep R H ι where
  act := X.act.comp ρ
  continuous_act := X.continuous_act.comp ρ.continuous

lemma res_act (ρ : H →ₜ* G) (g : H) : (X.res ρ).act g = X.act (ρ g) := rfl

lemma res_toCRep [IsTopologicalRing R] (ρ : H →ₜ* G) :
    (X.res ρ).toCRep = X.toCRep.res ρ := rfl

variable {X Y} in
lemma IsEquivariant.res {A : Matrix κ ι R} (h : X.IsEquivariant Y A) (ρ : H →ₜ* G) :
    (X.res ρ).IsEquivariant (Y.res ρ) A := fun g => h (ρ g)

/-- Extend scalars. -/
def map (φ : R →+* S) (hφ : Continuous φ) : MatRep S G ι where
  act := {
    toFun g := (X.act g).map φ
    map_one' := by rw [map_one, Matrix.map_one φ (map_zero φ) (map_one φ)]
    map_mul' _ _ := by rw [map_mul, Matrix.map_mul]
  }
  continuous_act := X.continuous_act.matrix_map hφ

lemma map_act (φ : R →+* S) (hφ : Continuous φ) (g : G) :
    (X.map φ hφ).act g = (X.act g).map φ := rfl

variable {X Y} in
lemma IsEquivariant.map {A : Matrix κ ι R} (h : X.IsEquivariant Y A)
    (φ : R →+* S) (hφ : Continuous φ) :
    (X.map φ hφ).IsEquivariant (Y.map φ hφ) (A.map φ) := fun _ => by
  rw [map_act, map_act, ← Matrix.map_mul, h, Matrix.map_mul]

variable (φ : R →+* S) (hφ : Continuous φ) (ρ : H →ₜ* G)

lemma map_res : (X.res ρ).map φ hφ = (X.map φ hφ).res ρ := rfl

section Triv

variable (R G ι) in
/-- Trivial representation. -/
def triv : MatRep R G ι where
  act := 1
  continuous_act := continuous_const

lemma triv_act (g : G) : (triv R G ι).act g = 1 := rfl

lemma isEquivariant_triv (A : Matrix κ ι R) :
    (triv R G ι).IsEquivariant (triv R G κ) A := fun _ => by
  rw [triv_act, triv_act, Matrix.one_mul, Matrix.mul_one]

lemma res_triv : (triv R G ι).res ρ = triv R H ι := rfl

lemma map_triv : (triv R G ι).map φ hφ = triv S G ι :=
  ext fun _ => Matrix.map_one φ (map_zero φ) (map_one φ)

end Triv

variable {ι' κ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
  {X' : MatRep R G ι'} {Y' : MatRep R G κ'}

section Sum

/-- Direct sum. -/
def sum : MatRep R G (ι ⊕ κ) where
  act := {
    toFun g := Matrix.fromBlocks (X.act g) 0 0 (Y.act g)
    map_one' := by rw [map_one, map_one, Matrix.fromBlocks_one]
    map_mul' _ _ := by
      simp only [map_mul, Matrix.fromBlocks_multiply, Matrix.zero_mul,
        Matrix.mul_zero, zero_add, add_zero]
  }
  continuous_act := X.continuous_act.matrix_fromBlocks
    continuous_const continuous_const Y.continuous_act

lemma sum_act (g : G) : (X.sum Y).act g = Matrix.fromBlocks (X.act g) 0 0 (Y.act g) := rfl

lemma res_sum : (X.sum Y).res ρ = (X.res ρ).sum (Y.res ρ) := rfl

lemma map_sum : (X.sum Y).map φ hφ = (X.map φ hφ).sum (Y.map φ hφ) :=
  ext fun _ => by
    simp only [map_act, sum_act, Matrix.fromBlocks_map, Matrix.map_zero φ (map_zero φ)]

variable {X Y} in
lemma IsEquivariant.sum {A : Matrix ι' ι R} {B : Matrix κ' κ R}
    (hA : X.IsEquivariant X' A) (hB : Y.IsEquivariant Y' B) :
    (X.sum Y).IsEquivariant (X'.sum Y') (Matrix.fromBlocks A 0 0 B) := fun g => by
  simp only [sum_act, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, hA g, hB g]

end Sum

section Dual
variable [ContinuousInv G]

/-- Contragredient representation (defined using matrix inverse so as to
commute definitionally with pullback along group homomorphisms). -/
def dual : MatRep R G ι where
  act := {
    toFun g := ((X.act g)⁻¹)ᵀ
    map_one' := by rw [inv_act, inv_one, map_one, Matrix.transpose_one]
    map_mul' _ _ := by
      rw [inv_act, inv_act, inv_act, mul_inv_rev, map_mul, Matrix.transpose_mul]
  }
  continuous_act := by
    change Continuous (fun g => ((X.act g)⁻¹)ᵀ)
    simp only [inv_act]
    exact (X.continuous_act.comp continuous_inv).matrix_transpose

lemma dual_act (g : G) : X.dual.act g = (X.act g⁻¹)ᵀ :=
  congrArg Matrix.transpose (X.inv_act g)

lemma dual_dual : X.dual.dual = X := ext fun _ => by
  rw [dual_act, dual_act, Matrix.transpose_transpose, inv_inv]

lemma res_dual [ContinuousInv H] : X.dual.res ρ = (X.res ρ).dual := rfl

lemma map_dual : X.dual.map φ hφ = (X.map φ hφ).dual :=
  ext fun _ => by rw [map_act, dual_act, dual_act, map_act, Matrix.transpose_map]

variable {X Y} in
lemma IsEquivariant.dual {A : Matrix κ ι R} (h : X.IsEquivariant Y A) :
    Y.dual.IsEquivariant X.dual Aᵀ := fun _ => by
  rw [dual_act, dual_act, ← Matrix.transpose_mul, ← Matrix.transpose_mul, h]

end Dual

section Tensor
variable [ContinuousMul R]

/-- Kronecker product. -/
def tensor : MatRep R G (ι × κ) where
  act := {
    toFun g := X.act g ⊗ₖ Y.act g
    map_one' := by rw [map_one, map_one, Matrix.one_kronecker_one]
    map_mul' _ _ := by rw [map_mul, map_mul, Matrix.mul_kronecker_mul]
  }
  continuous_act := continuous_matrix fun i j =>
    (X.continuous_act.matrix_elem i.1 j.1).mul (Y.continuous_act.matrix_elem i.2 j.2)

lemma tensor_act (g : G) : (X.tensor Y).act g = X.act g ⊗ₖ Y.act g := rfl

lemma res_tensor : (X.tensor Y).res ρ = (X.res ρ).tensor (Y.res ρ) := rfl

lemma map_tensor [ContinuousMul S] : (X.tensor Y).map φ hφ =
    (X.map φ hφ).tensor (Y.map φ hφ) := ext fun _ => Matrix.ext fun _ _ => map_mul φ _ _

variable {X Y} in
lemma IsEquivariant.tensor {A : Matrix ι' ι R} {B : Matrix κ' κ R}
    (hA : X.IsEquivariant X' A) (hB : Y.IsEquivariant Y' B) :
    (X.tensor Y).IsEquivariant (X'.tensor Y') (A ⊗ₖ B) := fun _ => by
  rw [tensor_act, tensor_act, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.mul_kronecker_mul]

end Tensor

end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
