module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Iso

/-! # Comparing coefficients over k = ℚ(i) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Common

namespace BSD.P4.Coeff
/-- Integral matrix equivariant over `k = ℚ(i)`. -/
def IsKEquivariant (A B : Coeff) (f : Matrix B.ι A.ι ℤ) : Prop :=
  ∀ ℓ : Nat.Primes, ∀ g ∈ gaussSub, B.act ℓ g * f.castInt _ = f.castInt _ * A.act ℓ g

/-- Isomorphism over `k`. -/
structure KIso (A B : Coeff) where
  matrix : MIso B.ι A.ι ℤ
  isKEquivariant : IsKEquivariant A B matrix.val

variable {A B C A' B' : Coeff}

theorem IsEquivariant.isKEquivariant {f : Matrix B.ι A.ι ℤ} (h : A.IsEquivariant B f) :
    A.IsKEquivariant B f :=
  fun ℓ g _ => h ℓ g

namespace IsKEquivariant
variable {f : Matrix B.ι A.ι ℤ}

theorem one (A : Coeff) : A.IsKEquivariant A 1 := (IsEquivariant.one A).isKEquivariant

theorem mul {f' : Matrix C.ι B.ι ℤ} (h' : B.IsKEquivariant C f') (h : A.IsKEquivariant B f) :
    A.IsKEquivariant C (f' * f) := by
  intro ℓ g hg
  rw [Matrix.castInt_mul, ← Matrix.mul_assoc, h' ℓ g hg, Matrix.mul_assoc, h ℓ g hg,
    Matrix.mul_assoc]

theorem inv {e : MIso B.ι A.ι ℤ} (h : A.IsKEquivariant B e.val) :
    B.IsKEquivariant A e.inv := by
  intro ℓ g hg
  calc
    _ = (e.inv * e.val).castInt _ * (A.act ℓ g * e.inv.castInt _) := by simp
    _ = _ := by
      rw [Matrix.castInt_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (A.act ℓ g),
        ← h ℓ g hg, Matrix.mul_assoc (B.act ℓ g), ← Matrix.castInt_mul, MIso.val_inv]
      simp

theorem sum {f' : Matrix B'.ι A'.ι ℤ} (h : A.IsKEquivariant B f) (h' : A'.IsKEquivariant B' f') :
    (A.sum A').IsKEquivariant (B.sum B') (.fromBlocks f 0 0 f') := by
  intro ℓ g hg
  rw [Matrix.castInt_fromBlocks, Matrix.castInt_zero, Matrix.castInt_zero, sum_act, sum_act,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, h ℓ g hg, h' ℓ g hg]
  simp

open scoped _root_.Matrix Kronecker

theorem tensor {f' : Matrix B'.ι A'.ι ℤ} (h : A.IsKEquivariant B f)
    (h' : A'.IsKEquivariant B' f') :
    (A.tensor A').IsKEquivariant (B.tensor B') (f ⊗ₖ f') := by
  intro ℓ g hg
  rw [Matrix.castInt_kronecker, tensor_act, tensor_act, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, h ℓ g hg, h' ℓ g hg]

theorem dual (h : A.IsKEquivariant B f) : B.dual.IsKEquivariant A.dual fᵀ := by
  intro ℓ g hg
  rw [Matrix.castInt_transpose, dual_act, dual_act, ← Matrix.transpose_mul,
    ← Matrix.transpose_mul, h ℓ g⁻¹ (gaussSub.inv_mem hg)]

theorem twist (h : A.IsKEquivariant B f) : A.twist.IsKEquivariant B.twist f := by
  intro ℓ g hg
  rw [twist_act, twist_act, Matrix.smul_mul, Matrix.mul_smul, h ℓ g hg]

theorem cartier (h : A.IsKEquivariant B f) :
    B.cartier.IsKEquivariant A.cartier fᵀ :=
  h.dual.twist

end IsKEquivariant

namespace KIso

@[ext] theorem ext {e e' : KIso A B} (h : e.matrix = e'.matrix) : e = e' := by
  cases e; cases e'; cases h; rfl

theorem inv (e : KIso A B) : B.IsKEquivariant A e.matrix.inv := e.isKEquivariant.inv

/-- Identity. -/
def refl (A : Coeff) : KIso A A := ⟨1, .one A⟩

/-- Inverse. -/
def symm (e : KIso A B) : KIso B A := ⟨e.matrix.symm, e.inv⟩

/-- Composite. -/
def trans (e : KIso A B) (e' : KIso B C) : KIso A C :=
  ⟨e'.matrix * e.matrix, e'.isKEquivariant.mul e.isKEquivariant⟩

/-- Restriction. -/
def ofIso (e : A ≅ B) : KIso A B :=
  ⟨toMIso e, e.hom.isEquivariant.isKEquivariant⟩

/-- Direct sum. -/
def sum (e : KIso A B) (e' : KIso A' B') : KIso (A.sum A') (B.sum B') :=
  ⟨e.matrix.sum e'.matrix, e.isKEquivariant.sum e'.isKEquivariant⟩

/-- Tensor. -/
def tensor (e : KIso A B) (e' : KIso A' B') : KIso (A.tensor A') (B.tensor B') :=
  ⟨e.matrix.tensor e'.matrix, e.isKEquivariant.tensor e'.isKEquivariant⟩

/-- Cartier dual, covariant convention. -/
def cartier (e : KIso A B) : KIso A.cartier B.cartier :=
  ⟨e.matrix.dual, e.inv.cartier⟩

end BSD.P4.Coeff.KIso

end OAI.NumberTheory.BirchSwinnertonDyer
