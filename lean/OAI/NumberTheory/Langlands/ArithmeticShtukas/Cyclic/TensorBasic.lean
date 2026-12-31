module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Tensor

/-! Elementary word tensor calculus. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

variable {n : ℕ} {E R S : Type}
variable {A B C A' B' C' : Word n E}

/-- Joined tensor indices. -/
scoped notation:65 a:65 " ⊕ₜ " b:66 => Idxs.join _ _ (a, b)

lemma split (i : Idxs (A ++ B)) : ∃ a b, a ⊕ₜ b = i := by
  obtain ⟨⟨a, b⟩, h⟩ := (Idxs.join A B).surjective i
  exact ⟨a, b, h⟩

lemma sum_join [AddCommMonoid R] (f : Idxs (A ++ B) → R) :
    ∑ i, f i = ∑ a : Idxs A, ∑ b : Idxs B, f (a ⊕ₜ b) := by
  rw [← (Idxs.join A B).sum_comp, Fintype.sum_prod_type]

lemma sum_empty [AddCommMonoid R] (f : Idxs ([] : Word n E) → R) :
    ∑ i, f i = f Idxs.empty :=
  Finset.sum_eq_single _ (fun b _ h => False.elim (h (Idxs.eq_empty b))) (by simp)

lemma join_eq {a a' : Idxs A} {b b' : Idxs B} :
    a ⊕ₜ b = a' ⊕ₜ b' ↔ a = a' ∧ b = b' := by simp

/-- Extensionality principle for tensors. -/
lemma vec_ext {u v : Vec A R} (h : ∀ i, u i Idxs.empty = v i Idxs.empty) :
    u = v :=
  Matrix.ext fun i j => by rw [Idxs.eq_empty j]; exact h _

lemma rename_apply (θ : E → E) (f : Mat A B R) (i j) :
    rename θ f (Idxs.rename θ _ i) (Idxs.rename θ _ j) = f i j := by
  simp [rename, Matrix.reindex]

lemma dualMat_apply (f : Mat A B R) (i j) :
    dualMat f (Idxs.dual _ i) (Idxs.dual _ j) = f j i := by
  simp [dualMat, Matrix.reindex]

variable [CommRing R] [CommRing S]

lemma tensor_apply (f : Mat A A' R) (g : Mat B B' R) (a b c d) :
    tensor f g (a ⊕ₜ b) (c ⊕ₜ d) = f a c * g b d := by
  simp [tensor, Matrix.reindex]

lemma permMat_apply (e : Idxs A ≃ Idxs B) (i j) :
    (permMat e : Mat A B R) i j = if i = e j then 1 else 0 :=
  Matrix.one_apply

lemma cup_apply (a b : Idxs A) (i) :
    (cup A : Vec _ R) (Idxs.dual A a ⊕ₜ b) i = if a = b then 1 else 0 := by
  simp [cup, Matrix.one_apply]

/-! ### Composition -/

lemma tensor_mul (f : Mat B C R) (g : Mat B' C' R) (u : Mat A B R) (v : Mat A' B' R) :
    tensor f g * tensor u v = tensor (f * u) (g * v) := by
  simp only [tensor, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.kronecker,
    Matrix.mul_kronecker_mul]

lemma tensor_one :
    tensor (1 : Mat A A R) (1 : Mat B B R) = 1 := by
  rw [tensor, Matrix.kronecker, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

lemma rename_mul (θ : E → E) (f : Mat B C R) (g : Mat A B R) :
    rename θ (f * g) = rename θ f * rename θ g := by
  simp only [rename, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

lemma dualMat_mul (f : Mat B C R) (g : Mat A B R) :
    dualMat (f * g) = dualMat g * dualMat f := by
  simp only [dualMat, Matrix.reindex_apply, Matrix.transpose_mul, Matrix.submatrix_mul_equiv]

lemma rename_one (θ : E → E) :
    rename θ (1 : Mat A A R) = 1 := by simp [rename, Matrix.reindex_apply]

lemma dualMat_one :
    dualMat (1 : Mat A A R) = 1 := by simp [dualMat, Matrix.reindex_apply]

lemma permMat_mul_apply (e : Idxs B ≃ Idxs C) (f : Mat A B R) (i j) :
    (permMat (R := R) e * f) (e i) j = f i j := by
  simp [Matrix.mul_apply, permMat_apply]

lemma mul_permMat_apply (e : Idxs A ≃ Idxs B) (f : Mat B C R) (i j) :
    (f * permMat (R := R) e) i j = f i (e j) := by
  simp [Matrix.mul_apply, permMat_apply]

lemma ident_rfl : (ident (A := A) (R := R) rfl) = 1 := rfl

lemma ident_mul_apply (h : B = C) (f : Mat A B R) (i j) :
    (ident (R := R) h * f) (Idxs.cast h i) j = f i j :=
  permMat_mul_apply (Idxs.cast h) f i j

lemma mul_ident_apply (h : A = B) (f : Mat B C R) (i j) :
    (f * ident (R := R) h) i j = f i (Idxs.cast h j) :=
  mul_permMat_apply (Idxs.cast h) f i j

lemma swap_apply (a : Idxs A) (b : Idxs B) (i : Idxs (B ++ A)) :
    swap (R := R) A B i (a ⊕ₜ b) = if i = b ⊕ₜ a then 1 else 0 := by
  simp [swap, permMat_apply]

lemma mul_swap_apply (f : Mat (B ++ A) C R) (i a b) :
    (f * swap (R := R) A B) i (a ⊕ₜ b) = f i (b ⊕ₜ a) := by
  simp [swap, mul_permMat_apply]

lemma swap_mul_apply (f : Mat C (A ++ B) R) (a b i) :
    (swap (R := R) A B * f) (b ⊕ₜ a) i = f (a ⊕ₜ b) i := by
  unfold swap
  simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    using permMat_mul_apply
      ((Idxs.join A B).symm.trans ((Equiv.prodComm _ _).trans (Idxs.join B A))) f (a ⊕ₜ b) i

lemma swap_tensor (f : Mat A A' R) (g : Mat B B' R) :
    swap (R := R) A' B' * tensor f g = tensor g f * swap (R := R) A B := by
  ext i j
  obtain ⟨_, _, rfl⟩ := split i
  obtain ⟨_, _, rfl⟩ := split j
  rw [swap_mul_apply, mul_swap_apply, tensor_apply, tensor_apply, mul_comm]

/-- Extract a matrix coefficient by acting on one leg of the cup. -/
lemma tensor_one_mul_cup_apply (f : Mat (dual A) B R) (i j k) :
    (tensor f (1 : Mat A A R) * cup (R := R) A) (i ⊕ₜ j) k = f i (Idxs.dual A j) := by
  rw [Matrix.mul_apply, sum_join, ← (Idxs.dual A).sum_comp]
  simp [tensor_apply, Matrix.one_apply, cup_apply]

lemma one_tensor_mul_cup_apply (f : Mat A B R) (i j k) :
    (tensor (1 : Mat (dual A) (dual A) R) f * cup (R := R) A) (Idxs.dual A i ⊕ₜ j) k = f j i := by
  rw [Matrix.mul_apply, sum_join, ← (Idxs.dual A).sum_comp]
  simp [tensor_apply, Matrix.one_apply, cup_apply]

lemma slide (f : Mat A B R) :
    tensor (1 : Mat (dual A) (dual A) R) f * cup (R := R) A =
      tensor (dualMat f) (1 : Mat B B R) * cup (R := R) B := by
  ext i j
  obtain ⟨a, _, rfl⟩ := split i
  obtain ⟨_, rfl⟩ := (Idxs.dual A).surjective a
  rw [one_tensor_mul_cup_apply, tensor_one_mul_cup_apply, dualMat_apply]

/-! ### Scalar changes -/

section
variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F)

omit [CommRing R] [CommRing S] in
lemma map_rename (φ : R → S) (θ : E → E) (f : Mat A B R) :
    (rename θ f).map φ = rename θ (f.map φ) := rfl

omit [CommRing R] [CommRing S] in
lemma map_dualMat (φ : R → S) (f : Mat A B R) :
    (dualMat f).map φ = dualMat (f.map φ) := rfl

lemma map_tensor (f : Mat A A' R) (g : Mat B B' R) :
    (tensor f g).map φ = tensor (f.map φ) (g.map φ) := by
  ext i j
  obtain ⟨_, _, rfl⟩ := split i
  obtain ⟨_, _, rfl⟩ := split j
  simp only [Matrix.map_apply, tensor_apply, map_mul]

lemma map_permMat (e : Idxs A ≃ Idxs B) :
    (permMat e).map φ = permMat e := by
  ext i j
  simp only [Matrix.map_apply, permMat_apply, apply_ite φ, map_one, map_zero]

lemma map_ident (h : A = B) :
    (ident h).map φ = ident h := map_permMat ..

lemma map_swap :
    (swap A B).map φ = swap A B := map_permMat ..

lemma map_cup :
    (cup A).map φ = cup A := by
  ext i j
  obtain ⟨a, _, rfl⟩ := split i
  obtain ⟨_, rfl⟩ := (Idxs.dual A).surjective a
  simp only [Matrix.map_apply, cup_apply, apply_ite φ, map_one, map_zero]

end

/-! ### Linearity -/

lemma tensor_add (f : Mat A A' R) (g h : Mat B B' R) :
    tensor f (g + h) = tensor f g + tensor f h := by
  simp only [tensor, Matrix.kronecker, Matrix.kronecker_add, Matrix.reindex_apply]
  rfl

lemma add_tensor (f g : Mat A A' R) (h : Mat B B' R) :
    tensor (f + g) h = tensor f h + tensor g h := by
  simp only [tensor, Matrix.kronecker, Matrix.add_kronecker, Matrix.reindex_apply]
  rfl

lemma tensor_smul (f : Mat A A' R) (c : R) (g : Mat B B' R) :
    tensor f (c • g) = c • tensor f g := by
  simp only [tensor, Matrix.kronecker, Matrix.kronecker_smul, Matrix.reindex_apply]
  rfl

lemma smul_tensor (c : R) (f : Mat A A' R) (g : Mat B B' R) :
    tensor (c • f) g = c • tensor f g := by
  simp only [tensor, Matrix.kronecker, Matrix.smul_kronecker, Matrix.reindex_apply]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
