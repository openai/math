module

public import OAI.Analysis.TensorNorm

/-!
# Block shear dilations

Combining a lower shear with a quarterTurn turn gives an invertible map on two copies of the
space. Its cube, reindexed over a product, is the block dilation. We prove intertwining
identities and operator norm bounds for the dilation and its inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.BlockShear
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {n m R S : Type*}

def blockIndexEquiv (n : Type*) : Fin 2 × n ≃ n ⊕ n where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun := Sum.elim (0,·) (1,·)
  left_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  right_inv := by rintro (x|x) <;> rfl

section

variable {p : Type*} (A B C D : Matrix m n R)

def blocks : Matrix (Fin 2 × m) (Fin 2 × n) R :=
  (fromBlocks A B C D).submatrix (blockIndexEquiv _) (blockIndexEquiv _)

lemma blocks_00 (i : m) (j : n) : blocks A B C D (0,i) (0,j) = A i j := rfl

lemma blocks_01 (i : m) (j : n) : blocks A B C D (0,i) (1,j) = B i j := rfl

lemma blocks_10 (i : m) (j : n) : blocks A B C D (1,i) (0,j) = C i j := rfl

lemma blocks_11 (i : m) (j : n) : blocks A B C D (1,i) (1,j) = D i j := rfl

lemma blocks_mul [Semiring R] [Fintype n] (E F G H : Matrix n p R) :
    blocks A B C D * blocks E F G H =
      blocks (A * E + B * G) (A * F + B * H)
             (C * E + D * G) (C * F + D * H) := by
  unfold blocks
  rw [submatrix_mul_equiv, fromBlocks_multiply]

lemma blocks_add [Add R] (E F G H : Matrix m n R) :
    blocks A B C D + blocks E F G H =
      blocks (A+E) (B+F) (C+G) (D+H) := by
  unfold blocks
  rw [← fromBlocks_add]
  rfl

lemma blocks_neg [Neg R] :
    -blocks A B C D = blocks (-A) (-B) (-C) (-D) := by
  unfold blocks
  rw [← fromBlocks_neg]
  rfl

lemma blocks_sub [AddGroup R] (E F G H : Matrix m n R) :
    blocks A B C D - blocks E F G H =
      blocks (A-E) (B-F) (C-G) (D-H) := by
  simp only [sub_eq_add_neg, blocks_add, blocks_neg]

lemma blocks_map (f : R → S) :
    (blocks A B C D).map f =
      blocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  unfold blocks
  rw [← fromBlocks_map]
  rfl

lemma blocks_diag [Semiring R] :
    blocks A 0 0 A = (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ A := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [blocks_00, blocks_01, blocks_10, blocks_11, Matrix.one_apply]

lemma blocks_one [Semiring R] [DecidableEq n] :
    blocks (1 : Matrix n n R) 0 0 1 = 1 := by
  rw [blocks_diag, one_kronecker_one]

end

section

variable [Semiring R] [DecidableEq n]

def lower (A : Matrix n n R) :=
  blocks 1 0 A 1

lemma lower_zero :
    lower (0 : Matrix n n R) = 1 :=
  blocks_one

lemma lower_add [Fintype n] (A B : Matrix n n R) :
    lower (A + B) = lower A * lower B := by
  simp [lower, blocks_mul]

lemma lower_single (A : Matrix n n R) :
    lower A = 1 + single (1 : Fin 2) (0 : Fin 2) 1 ⊗ₖ A := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [lower, blocks_00, blocks_01, blocks_10, blocks_11, Matrix.one_apply,
      Matrix.single]

lemma lower_map [Semiring S] (A : Matrix n n R) (f : R →+* S) :
    (lower A).map f = lower (A.map f) := by
  simp [lower, blocks_map]

end

section

variable [Ring R] [DecidableEq n]

def quarterTurn (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :=
  blocks (0 : Matrix n n R) (-1) 1 0

lemma quarterTurn_kronecker :
    quarterTurn n R = !![(0:R), -1; 1, 0] ⊗ₖ (1 : Matrix n n R) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurn, blocks_00, blocks_01, blocks_10, blocks_11]

variable [Fintype n]

lemma quarterTurn_mul :
    quarterTurn n R * quarterTurn n R = -1 := by
  calc
    _ = -blocks (1 : Matrix n n R) 0 0 1 := by simp [quarterTurn, blocks_mul, blocks_neg]
    _ = -1 := by rw [blocks_one]

def lowerUnit (A : Matrix n n R) :
    (Matrix (Fin 2 × n) (Fin 2 × n) R)ˣ where
  val := lower A
  inv := lower (-A)
  val_inv := by rw [← lower_add, add_neg_cancel, lower_zero]
  inv_val := by rw [← lower_add, neg_add_cancel, lower_zero]

def quarterTurnUnit (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [Ring R] :
    (Matrix (Fin 2 × n) (Fin 2 × n) R)ˣ where
  val := quarterTurn n R
  inv := -quarterTurn n R
  val_inv := by rw [mul_neg, quarterTurn_mul, neg_neg]
  inv_val := by rw [neg_mul, quarterTurn_mul, neg_neg]

def shearStep (A : Matrix n n R) :=
  lowerUnit A * quarterTurnUnit n R

def triple (A B : Matrix n n R) :=
  shearStep A * shearStep B * shearStep A

variable (A B : Matrix n n R)

lemma shearStep_factor : (shearStep A).val = lower A * quarterTurn n R := rfl

lemma shearStep_val : (shearStep A).val = blocks 0 (-1) 1 (-A) := by
  simp [shearStep_factor, lower, quarterTurn, blocks_mul]

lemma shearStep_inv : (shearStep A)⁻¹.val = blocks (-A) 1 (-1) 0 := by
  change -quarterTurn n R * lower (-A) = _
  simp [lower, quarterTurn, blocks_neg, blocks_mul]

lemma shearStep_map [Ring S] (f : R →+* S) :
    (shearStep A).val.map f = (shearStep (A.map f)).val := by
  simp [shearStep_val, blocks_map, Matrix.map_neg f f.map_neg]

lemma triple_factor :
    (triple A B).val = (shearStep A).val * (shearStep B).val * (shearStep A).val := rfl

lemma triple_factor_inv :
    (triple A B)⁻¹.val =
      (shearStep A)⁻¹.val * ((shearStep B)⁻¹.val * (shearStep A)⁻¹.val) := rfl

lemma triple_val :
    (triple A B).val = blocks B (1 - B * A) (A * B - 1)
      (A - (A * B - 1) * A) := by
  simp [triple_factor, shearStep_val, blocks_mul, sub_eq_add_neg, add_comm]

lemma triple_exact (h : A * B = 1) (h' : B * A = 1) :
    (triple A B).val = blocks B 0 0 A := by
  simp [triple_val, h, h']

lemma triple_exact_inv (h : A * B = 1) (h' : B * A = 1) :
    (triple A B)⁻¹.val = blocks A 0 0 B := by
  apply (triple A B).isUnit.mul_right_inj.mp
  rw [Units.mul_inv]
  simp [triple_exact A B h h', blocks_mul, h, h', blocks_one]

lemma triple_map [Ring S] (f : R →+* S) :
    (triple A B).val.map f = (triple (A.map f) (B.map f)).val := by
  simp only [triple_factor, Matrix.map_mul, shearStep_map]

lemma triple_inv_map [Ring S] (f : R →+* S) :
    (triple A B)⁻¹.val.map f = (triple (A.map f) (B.map f))⁻¹.val := by
  apply (triple (A.map f) (B.map f)).isUnit.mul_right_inj.mp
  rw [Units.mul_inv, ← triple_map, ← Matrix.map_mul, Units.mul_inv]
  simp

end

lemma lower_det [CommRing R] [DecidableEq n] [Fintype n] (A : Matrix n n R) :
    (lower A).det = 1 := by
  rw [lower, blocks, det_submatrix_equiv_self, det_fromBlocks_zero₁₂,
    det_one, mul_one]

lemma quarterTurn_det [CommRing R] [DecidableEq n] [Fintype n] :
    (quarterTurn n R).det = 1 := by
  rw [quarterTurn_kronecker, det_kronecker]
  simp [det_fin_two]

lemma shearStep_det [CommRing R] [DecidableEq n] [Fintype n] (A : Matrix n n R) :
    (shearStep A).val.det = 1 := by
  rw [shearStep_factor, det_mul, lower_det, quarterTurn_det, mul_one]

lemma triple_det [CommRing R] [DecidableEq n] [Fintype n] (A B : Matrix n n R) :
    (triple A B).val.det = 1 := by
  simp only [triple_factor, det_mul, shearStep_det, mul_one]

section Intertwine

variable [Ring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {A' : Matrix n n R} {P : Matrix m n R}

lemma lower_intertwine (h : A * P = P * A') :
    lower A * ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) * lower A' := by
  simp [← blocks_diag, lower, blocks_mul, h]

lemma shearStep_intertwine (h : A * P = P * A') :
    (shearStep A).val * ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) * (shearStep A').val := by
  simp [← blocks_diag, shearStep_val, blocks_mul, h]

lemma triple_intertwine {B : Matrix m m R} {B' : Matrix n n R}
    (h : A * P = P * A') (g : B * P = P * B') :
    (triple A B).val * ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) * (triple A' B').val := by
  rw [triple_factor, triple_factor]
  rw [Matrix.mul_assoc, shearStep_intertwine h, ← Matrix.mul_assoc,
      Matrix.mul_assoc (shearStep A).val, shearStep_intertwine g,
      ← Matrix.mul_assoc, shearStep_intertwine h, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]

end Intertwine

/-- Reassociate the double register on input `m × n`, to bundle together
the auxiliary indices (doubled mode and mode) `Fin 2 × m`. -/
def reshuffle (P : Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) R) :
    Matrix ((Fin 2 × m) × n) ((Fin 2 × m) × n) R :=
  reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm P

lemma reshuffle_mul [Fintype m] [Fintype n] [Semiring R]
    (P Q : Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) R) :
    reshuffle (P * Q) = reshuffle P * reshuffle Q := by
  simp [reshuffle, submatrix_mul_equiv]

lemma reshuffle_kronecker [DecidableEq m] [Semiring R]
    (P : Matrix n n R) :
    reshuffle ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
      ((1 : Matrix m m R) ⊗ₖ P)) =
    (1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P := by
  rw [← one_kronecker_one]
  ext ⟨⟨a,i⟩,x⟩ ⟨⟨b,j⟩,y⟩
  exact (mul_assoc _ _ _).symm

section

variable [Ring R] [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (A : Matrix (m × n) (m × n) R)

def blockDilation :
    (Matrix ((Fin 2 × m) × n) ((Fin 2 × m) × n) R)ˣ :=
  Units.map (reindexRingEquiv R (Equiv.prodAssoc ..).symm).toMulEquiv.toMonoidHom
    (triple A A)

lemma blockDilation_val :
    (blockDilation A).val = reshuffle (triple A A).val := rfl

lemma blockDilation_inv :
    (blockDilation A)⁻¹.val = reshuffle (triple A A)⁻¹.val := rfl

lemma blockDilation_map [Ring S] (f : R →+* S) :
    (blockDilation A).val.map f = (blockDilation (A.map f)).val := by
  rw [blockDilation_val, blockDilation_val, ← triple_map]
  rfl

lemma blockDilation_inv_map [Ring S] (f : R →+* S) :
    (blockDilation A)⁻¹.val.map f = (blockDilation (A.map f))⁻¹.val := by
  rw [blockDilation_inv, blockDilation_inv, ← triple_inv_map]
  rfl

lemma blockDilation_intertwine (B : Matrix (m × n) (m × n) R) (P : Matrix n n R)
    (h : A * ((1 : Matrix m m R) ⊗ₖ P) = ((1 : Matrix m m R) ⊗ₖ P) * B) :
    (blockDilation A).val * ((1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P) =
    ((1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P) * (blockDilation B).val := by
  rw [blockDilation_val, blockDilation_val, ← reshuffle_kronecker,
      ← reshuffle_mul, ← reshuffle_mul,
      triple_intertwine h h]

end

section

variable [CommRing R] [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]

lemma blockDilation_det (A : Matrix (m × n) (m × n) R) :
    (blockDilation A).val.det = 1 := by
  rw [blockDilation_val, reshuffle, det_reindex_self, triple_det]

lemma blockDilation_perfect (P : Matrix n n R) (h : P * P = 1) :
    (blockDilation ((1 : Matrix m m R) ⊗ₖ P)).val =
      (1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P := by
  have h' : ((1 : Matrix m m R) ⊗ₖ P) * ((1 : Matrix m m R) ⊗ₖ P) = 1 := by
    rw [← mul_kronecker_mul, h, one_mul, one_kronecker_one]
  rw [blockDilation_val, triple_exact _ _ h' h', blocks_diag, reshuffle_kronecker]

lemma blockDilation_perfect_inv (P : Matrix n n R) (h : P * P = 1) :
    (blockDilation ((1 : Matrix m m R) ⊗ₖ P))⁻¹.val =
      (1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P := by
  apply (blockDilation ((1 : Matrix m m R) ⊗ₖ P)).isUnit.mul_right_inj.mp
  rw [Units.mul_inv, blockDilation_perfect P h, ← mul_kronecker_mul, h, one_mul, one_kronecker_one]

end

section Norm

variable [RCLike R] [Fintype m] [Fintype n] [DecidableEq n]

lemma norm_blocks (A B C D : Matrix m n R) :
    ‖blocks A B C D‖ ≤ (‖A‖ + ‖B‖) + (‖C‖ + ‖D‖) := by
  rw [blocks, l2_opNorm_submatrix_equiv]
  exact l2_opNorm_fromBlocks ..

lemma norm_quarterTurn : ‖quarterTurn n R‖ ≤ 2 := by
  apply (norm_blocks _ _ _ _).trans
  simp only [norm_zero, norm_neg, zero_add, add_zero]
  linarith [l2_opNorm_one_le (K := R) (n := n)]

lemma norm_lower (A : Matrix n n R) :
    ‖lower A‖ ≤ 1 + ‖A‖ := by
  rw [lower_single]
  apply (norm_add_le _ _).trans
  rw [l2_opNorm_kronecker, l2_opNorm_single, show ‖(1:R)‖ = 1 from norm_one, one_mul]
  gcongr
  exact l2_opNorm_one_le

lemma norm_shearStep (A : Matrix n n R) :
    ‖(shearStep A).val‖ ≤ 2 + ‖A‖ := by
  rw [shearStep_val]
  apply (norm_blocks _ _ _ _).trans
  simp only [norm_zero, norm_neg]
  linarith [l2_opNorm_one_le (K := R) (n := n)]

lemma norm_shearStep_inv (A : Matrix n n R) :
    ‖(shearStep A)⁻¹.val‖ ≤ 2 + ‖A‖ := by
  rw [shearStep_inv]
  apply (norm_blocks _ _ _ _).trans
  simp only [norm_zero, norm_neg]
  linarith [l2_opNorm_one_le (K := R) (n := n)]

lemma shearStep_sub (A B : Matrix n n R) :
    ‖(shearStep A).val - (shearStep B).val‖ ≤ ‖A - B‖ := by
  rw [shearStep_val, shearStep_val, blocks_sub]
  apply (norm_blocks _ _ _ _).trans
  rw [sub_self, sub_self, sub_self, neg_sub_neg, norm_sub_rev]
  simp

lemma shearStep_inv_sub (A B : Matrix n n R) :
    ‖(shearStep A)⁻¹.val - (shearStep B)⁻¹.val‖ ≤ ‖A - B‖ := by
  rw [shearStep_inv, shearStep_inv, blocks_sub]
  apply (norm_blocks _ _ _ _).trans
  rw [neg_sub_neg, norm_sub_rev]
  simp

private lemma cube_sub {A : Type*} [SeminormedRing A] {a b : A} {c d : ℝ}
    (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) (h : ‖a-b‖ ≤ d) :
    ‖a*a*a - b*b*b‖ ≤ 3 * c^2 * d := by
  have hm {x y : A} {r s : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ s) : ‖x*y‖ ≤ r*s :=
    (norm_mul_le ..).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))
  calc
    _ = ‖a*a*(a-b) + a*(a-b)*b + (a-b)*b*b‖ := by
      rw [mul_sub, mul_sub, sub_mul, sub_mul, sub_mul, mul_assoc a a b]
      congr 1
      abel
    _ ≤ (‖a*a*(a-b)‖ + ‖a*(a-b)*b‖) + ‖(a-b)*b*b‖ :=
      (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ (c*c*d + c*d*c) + d*c*c :=
      add_le_add (add_le_add (hm (hm ha ha) h) (hm (hm ha h) hb)) (hm (hm h hb) hb)
    _ = _ := by ring

lemma triple_same_sub {A B : Matrix n n R} {r : ℝ} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) :
    ‖(triple A A).val - (triple B B).val‖ ≤ 3 * (2+r)^2 * ‖A-B‖ ∧
    ‖(triple A A)⁻¹.val - (triple B B)⁻¹.val‖ ≤ 3 * (2+r)^2 * ‖A-B‖ := by
  exact ⟨cube_sub ((norm_shearStep _).trans (by gcongr))
      ((norm_shearStep _).trans (by gcongr)) (shearStep_sub A B), by
    rw [triple_factor_inv, triple_factor_inv, ← mul_assoc, ← mul_assoc]
    exact cube_sub ((norm_shearStep_inv _).trans (by gcongr))
      ((norm_shearStep_inv _).trans (by gcongr)) (shearStep_inv_sub A B)⟩

lemma blockDilation_sub [DecidableEq m] {A B : Matrix (m × n) (m × n) R}
    {r : ℝ} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) :
    ‖(blockDilation A).val - (blockDilation B).val‖ ≤ 3 * (2+r)^2 * ‖A-B‖ ∧
    ‖(blockDilation A)⁻¹.val - (blockDilation B)⁻¹.val‖ ≤ 3 * (2+r)^2 * ‖A-B‖ := by
  have t (X Y : Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) R) :
      ‖reshuffle X - reshuffle Y‖ = ‖X-Y‖ :=
    (l2_opNorm_reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm (X-Y))
  simpa only [blockDilation_val, blockDilation_inv, t] using triple_same_sub ha hb

end Norm

end OAI.Analysis.BlockShear
