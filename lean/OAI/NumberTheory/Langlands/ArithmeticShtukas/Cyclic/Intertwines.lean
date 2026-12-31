module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Rho

/-! Elementary constructions of intertwiners. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

variable {n : ℕ} {E R : Type} [CommRing R]
variable {A B C A' B' : Word n E}

lemma intertwines_one : Intertwines (1 : Mat A A R) := by intro; simp

lemma intertwines_zero : Intertwines (0 : Mat A B R) := by intro; simp

lemma Intertwines.add {f k : Mat A B R} (hf : Intertwines f) (hk : Intertwines k) :
    Intertwines (f + k) :=
  fun g => by rw [Matrix.mul_add, Matrix.add_mul, hf g, hk g]

lemma Intertwines.smul {f : Mat A B R} (hf : Intertwines f) (c : R) :
    Intertwines (c • f) :=
  fun g => by rw [Matrix.mul_smul, Matrix.smul_mul, hf g]

lemma Intertwines.mul {f : Mat B C R} {k : Mat A B R}
    (hf : Intertwines f) (hk : Intertwines k) : Intertwines (f * k) :=
  fun g => by rw [← Matrix.mul_assoc, hf g, Matrix.mul_assoc, hk g, ← Matrix.mul_assoc]

lemma Intertwines.transpose {f : Mat A B R} (hf : Intertwines f) : Intertwines fᵀ :=
  fun g => by
    simpa only [Matrix.transpose_mul, rho_transD, Matrix.transpose_transpose] using
      congrArg Matrix.transpose (hf (transD g)).symm

lemma Intertwines.tensor {f : Mat A B R} {k : Mat A' B' R}
    (hf : Intertwines f) (hk : Intertwines k) : Intertwines (tensor f k) :=
  fun g => by rw [rho_append, rho_append, tensor_mul, tensor_mul, hf g, hk g]

lemma Intertwines.dualMat {f : Mat A B R} (hf : Intertwines f) : Intertwines (dualMat f) :=
  fun g => by rw [rho_dual, rho_dual, ← dualMat_mul, ← dualMat_mul, hf g⁻¹]

lemma Intertwines.rename {f : Mat A B R} (hf : Intertwines f) (θ : E → E) :
    Intertwines (rename θ f) :=
  fun g => by rw [rho_relabel, rho_relabel, ← rename_mul, ← rename_mul, hf]

lemma intertwines_ident (h : A = B) : Intertwines (ident (R := R) h) := by
  cases h
  exact intertwines_one

lemma intertwines_swap : Intertwines (swap (R := R) A B) :=
  fun g => by rw [rho_append, rho_append, swap_tensor]

lemma intertwines_cup : Intertwines (cup (R := R) A) := by
  intro g
  rw [rho_append, rho_dual, rho_nil, Matrix.mul_one]
  calc
    _ = tensor (dualMat (rho A g⁻¹)) (1 : Mat A A R) *
        (tensor (1 : Mat (dual A) (dual A) R) (rho A g) * cup (R := R) A) := by
          rw [← Matrix.mul_assoc, tensor_mul, Matrix.mul_one, Matrix.one_mul]
    _ = _ := by
      rw [slide, ← Matrix.mul_assoc, tensor_mul, ← dualMat_mul, ← rho_mul,
        mul_inv_cancel, rho_one, dualMat_one, Matrix.one_mul, tensor_one, Matrix.one_mul]

lemma Intertwines.map_equiv {S : Type} [CommRing S] {f : Mat A B R}
    (hf : Intertwines f) (φ : R ≃+* S) : Intertwines (f.map φ) := by
  intro y
  let g := mapD (φ.symm : S →+* R) y
  have hg : mapD φ g = y := by
    funext σ
    apply Units.ext
    ext i j
    exact φ.apply_symm_apply _
  rw [← hg, ← map_rho (φ := φ), ← map_rho (φ := φ),
    ← Matrix.map_mul, ← Matrix.map_mul, hf g]

lemma intertwines_of_injective {S : Type} [CommRing S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S]
    {f : Mat A B R} {φ : F} (hφ : Function.Injective φ)
    (hf : Intertwines (f.map φ)) : Intertwines f := by
  intro g
  have h := hf (mapD φ g)
  rw [← map_rho (φ := φ), ← map_rho (φ := φ), ← Matrix.map_mul, ← Matrix.map_mul] at h
  ext i j
  exact hφ (Matrix.ext_iff.mpr h i j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
