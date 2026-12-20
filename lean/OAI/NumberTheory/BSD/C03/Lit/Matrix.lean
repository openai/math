module

public import OAI.NumberTheory.BSD.C03.Lit.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Algebra of literal matrices

Matrices act on column vectors, multiplication right to left.
Use explicit type annotations on `0` and `1` in products; there is no
ring instance. Scalars act on the left (functions `ℕ+ → ℂ`).
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD.Lit.Space.Mat

variable {X Y Z W U V : Space}

variable {ι : Type*}

-- Help simplifier when the index type has not been unfolded.
@[simp] theorem tens_mk_eq_mk (D) (i i' : X.idx D) (j j' : Y.idx D) :
    @Eq ((X.tens Y).idx D) (i,j) (i',j') ↔ i = i' ∧ j = j' :=
  ⟨Prod.mk.inj, by rintro ⟨rfl,rfl⟩; rfl⟩

@[simp] theorem sum_inl_eq_inl (D) (i i' : X.idx D) :
    @Eq ((X.sum Y).idx D) (Sum.inl i) (Sum.inl i') ↔ i = i' :=
  ⟨Sum.inl.inj, by rintro rfl; rfl⟩

@[simp] theorem sum_inr_eq_inr (D) (i i' : Y.idx D) :
    @Eq ((X.sum Y).idx D) (Sum.inr i) (Sum.inr i') ↔ i = i' :=
  ⟨Sum.inr.inj, by rintro rfl; rfl⟩

/-! ## Composition -/

def eval (D : ℕ+) : X.Mat Y →+ Matrix (Y.idx D) (X.idx D) ℂ where
  toFun A := A D
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem sum_apply (s : Finset ι) (f : ι → X.Mat Y) (D) :
    (∑ i ∈ s, f i) D = ∑ i ∈ s, f i D := map_sum (eval D) ..

theorem mul_assoc (A : Z.Mat W) (B : Y.Mat Z) (C : X.Mat Y) :
    A * B * C = A * (B * C) :=
  ext fun D => Matrix.mul_assoc (A D) (B D) (C D)

@[simp] theorem one_mul (A : X.Mat Y) : (1 : Y.Mat Y) * A = A := by
  apply ext; intro; simp

@[simp] theorem mul_one (A : X.Mat Y) : A * (1 : X.Mat X) = A := by
  apply ext; intro; simp

@[simp] theorem zero_mul (A : X.Mat Y) : (0 : Y.Mat Z) * A = 0 := by
  apply ext; intro; simp

@[simp] theorem mul_zero (A : Y.Mat Z) : A * (0 : X.Mat Y) = 0 := by
  apply ext; intro; simp

@[simp] theorem neg_mul (A : Y.Mat Z) (B : X.Mat Y) : -A * B = -(A * B) := by
  apply ext; intro; simp

@[simp] theorem mul_neg (A : Y.Mat Z) (B : X.Mat Y) : A * -B = -(A * B) := by
  apply ext; intro; simp

theorem add_mul (A A' : Y.Mat Z) (B : X.Mat Y) :
    (A + A') * B = A * B + A' * B :=
  ext fun D => Matrix.add_mul (A D) (A' D) (B D)

theorem mul_add (A : Y.Mat Z) (B B' : X.Mat Y) :
    A * (B + B') = A * B + A * B' :=
  ext fun D => Matrix.mul_add (A D) (B D) (B' D)

theorem sub_mul (A A' : Y.Mat Z) (B : X.Mat Y) :
    (A - A') * B = A * B - A' * B :=
  ext fun D => Matrix.sub_mul (A D) (A' D) (B D)

theorem mul_sub (A : Y.Mat Z) (B B' : X.Mat Y) :
    A * (B - B') = A * B - A * B' :=
  ext fun D => Matrix.mul_sub (A D) (B D) (B' D)

theorem sum_mul (s : Finset ι) (f : ι → Y.Mat Z) (A : X.Mat Y) :
    (∑ i ∈ s, f i) * A = ∑ i ∈ s, f i * A := by
  apply ext; intro; simp [Matrix.sum_mul]

theorem mul_sum (A : Y.Mat Z) (s : Finset ι) (f : ι → X.Mat Y) :
    A * (∑ i ∈ s, f i) = ∑ i ∈ s, A * f i := by
  apply ext; intro; simp [Matrix.mul_sum]

/-! ## Transpose -/

@[simp] theorem transpose_transpose (A : X.Mat Y) :
    A.transpose.transpose = A := rfl

@[simp] theorem transpose_zero : (0 : X.Mat Y).transpose = 0 := rfl

@[simp] theorem transpose_one : (1 : X.Mat X).transpose = 1 := by
  apply ext; intro; simp

@[simp] theorem transpose_neg (A : X.Mat Y) :
    (-A).transpose = -A.transpose := rfl

@[simp] theorem transpose_add (A B : X.Mat Y) :
    (A+B).transpose = A.transpose + B.transpose := rfl

@[simp] theorem transpose_sub (A B : X.Mat Y) :
    (A-B).transpose = A.transpose - B.transpose := rfl

@[simp] theorem transpose_mul (A : Y.Mat Z) (B : X.Mat Y) :
    (A * B).transpose = B.transpose * A.transpose :=
  ext fun D => Matrix.transpose_mul (A D) (B D)

/-! ## Tensor -/

@[simp] theorem tens_apply_apply (A : X.Mat Y) (B : Z.Mat W) (D)
    (i : (Y.tens W).idx D) (j : (X.tens Z).idx D) :
    A.tens B D i j = A D i.1 j.1 * B D i.2 j.2 := rfl

@[simp] theorem zero_tens (B : Z.Mat W) : (0 : X.Mat Y).tens B = 0 := by
  ext; simp

@[simp] theorem tens_zero (A : X.Mat Y) : A.tens (0 : Z.Mat W) = 0 := by
  ext; simp

@[simp] theorem neg_tens (A : X.Mat Y) (B : Z.Mat W) :
    (-A).tens B = -(A.tens B) := by ext; simp

@[simp] theorem tens_neg (A : X.Mat Y) (B : Z.Mat W) :
    A.tens (-B) = -(A.tens B) := by ext; simp

theorem add_tens (A A' : X.Mat Y) (B : Z.Mat W) :
    (A+A').tens B = A.tens B + A'.tens B := by
  ext; simp [_root_.add_mul]

theorem tens_add (A : X.Mat Y) (B B' : Z.Mat W) :
    A.tens (B+B') = A.tens B + A.tens B' := by
  ext; simp [_root_.mul_add]

theorem sub_tens (A A' : X.Mat Y) (B : Z.Mat W) :
    (A-A').tens B = A.tens B - A'.tens B := by
  ext; simp [_root_.sub_mul]

theorem tens_sub (A : X.Mat Y) (B B' : Z.Mat W) :
    A.tens (B-B') = A.tens B - A.tens B' := by
  ext; simp [_root_.mul_sub]

@[simp] theorem one_tens_one : (1 : X.Mat X).tens (1 : Y.Mat Y) = 1 := by
  apply ext
  intro
  simp [tens_apply]
  congr!

@[simp] theorem transpose_tens (A : X.Mat Y) (B : Z.Mat W) :
    (A.tens B).transpose = A.transpose.tens B.transpose := rfl

theorem tens_mul_tens (A : Y.Mat Z) (B : U.Mat V) (C : X.Mat Y) (E : W.Mat U) :
    A.tens B * C.tens E = (A * C).tens (B * E) :=
  ext fun D => (Matrix.mul_kronecker_mul (A D) (C D) (B D) (E D)).symm

/-! ## Scalars -/

instance : SMul (ℕ+ → ℂ) (X.Mat Y) :=
  ⟨fun s A => ⟨fun D => s D • A D⟩⟩

instance : Module (ℕ+ → ℂ) (X.Mat Y) :=
  Function.Injective.module _ (⟨⟨DFunLike.coe,rfl⟩,fun _ _ => rfl⟩)
    DFunLike.coe_injective (fun _ _ => rfl)

@[simp] theorem smul_apply (s : ℕ+ → ℂ) (A : X.Mat Y) (D) :
    (s • A) D = s D • A D := rfl

@[simp] theorem nsmul_apply (n : ℕ) (A : X.Mat Y) (D) :
    (n • A) D = n • A D := rfl

@[simp] theorem zsmul_apply (n : ℤ) (A : X.Mat Y) (D) :
    (n • A) D = n • A D := rfl

variable (s t : ℕ+ → ℂ)

theorem smul_mul (A : Y.Mat Z) (B : X.Mat Y) :
    (s • A) * B = s • (A * B) :=
  ext fun D => Matrix.smul_mul (s D) (A D) (B D)

theorem mul_smul (A : Y.Mat Z) (B : X.Mat Y) :
    A * (s • B) = s • (A * B) :=
  ext fun D => Matrix.mul_smul (A D) (s D) (B D)

@[simp] theorem transpose_smul (A : X.Mat Y) :
    (s • A).transpose = s • A.transpose := rfl

theorem smul_tens (A : X.Mat Y) (B : Z.Mat W) :
    (s • A).tens B = s • (A.tens B) := by
  ext; simp [_root_.mul_assoc]

theorem tens_smul (A : X.Mat Y) (B : Z.Mat W) :
    A.tens (s • B) = s • (A.tens B) := by
  ext; simp [mul_left_comm]

def scalar (X : Space) (s : ℕ+ → ℂ) : X.Mat X :=
  s • (1 : X.Mat X)

theorem scalar_apply (D) [DecidableEq (X.idx D)] :
    scalar X s D = s D • (1 : Matrix (X.idx D) _ ℂ) := by
  rw [scalar,smul_apply,one_apply]

@[simp] theorem scalar_apply_apply (D) (i j : X.idx D) :
    scalar X s D i j = if i = j then s D else 0 := by
  simp [scalar_apply, Matrix.one_apply]

@[simp] theorem scalar_zero : scalar X 0 = 0 := zero_smul _ _
@[simp] theorem scalar_one : scalar X 1 = 1 := one_smul _ _

theorem scalar_add : scalar X (s+t) = scalar X s + scalar X t :=
  add_smul ..

@[simp] theorem scalar_neg : scalar X (-s) = -scalar X s :=
  neg_smul ..

theorem scalar_sub : scalar X (s-t) = scalar X s - scalar X t :=
  sub_smul ..

@[simp] theorem transpose_scalar : (scalar X s).transpose = scalar X s := by
  simp [scalar]

theorem scalar_mul (A : X.Mat Y) : scalar Y s * A = s • A := by
  rw [scalar, smul_mul, one_mul]

theorem mul_scalar (A : X.Mat Y) : A * scalar X s = s • A := by
  rw [scalar, mul_smul, mul_one]

theorem scalar_mul_scalar : scalar X s * scalar X t = scalar X (s*t) := by
  rw [scalar_mul, scalar, scalar, smul_smul]

theorem scalar_tens_scalar :
    (scalar X s).tens (scalar Y t) = scalar (X.tens Y) (s*t) := by
  unfold scalar
  rw [smul_tens, tens_smul, smul_smul, one_tens_one]

theorem unit_scalar (A : unit.Mat unit) :
    A = scalar unit (fun D => A D () ()) := by
  ext D i j
  cases i; cases j; simp

theorem unit_ext {A B : unit.Mat unit} (h : ∀ D, A D () () = B D () ()) : A = B := by
  ext D i j
  cases i; cases j; exact h D

/-! ## Diagonal -/

def diagonal (x : ∀ D, X.idx D → ℂ) : X.Mat X :=
  ⟨fun D => Matrix.diagonal (x D)⟩

section
variable (x y : ∀ D, X.idx D → ℂ)

theorem diagonal_apply (D) [dec : DecidableEq (X.idx D)] :
    diagonal x D = Matrix.diagonal (x D) := by
  rw [Subsingleton.elim dec (Classical.typeDecidableEq _)]
  rfl

@[simp] theorem diagonal_apply_apply (D) (i j : X.idx D) :
    diagonal x D i j = if i = j then x D i else 0 := rfl

@[simp] theorem transpose_diagonal : (diagonal x).transpose = diagonal x := by
  apply ext; intro; simp [diagonal_apply]

theorem diagonal_mul_diagonal : diagonal x * diagonal y = diagonal (x*y) :=
  ext fun D => Matrix.diagonal_mul_diagonal (x D) (y D)

theorem diagonal_mul (A : Y.Mat X) (D i j) :
    (diagonal x * A) D i j = x D i * A D i j :=
  Matrix.diagonal_mul ..

theorem mul_diagonal (A : X.Mat Y) (D i j) :
    (A * diagonal x) D i j = A D i j * x D j :=
  Matrix.mul_diagonal ..

theorem scalar_eq_diagonal :
    scalar X s = diagonal (fun D _ => s D) := by
  ext; simp

end

/-! ## Index maps -/

def ofFn (f : ∀ D, X.idx D → Y.idx D) : X.Mat Y :=
  ⟨fun D => Matrix.of fun i j => if f D j = i then 1 else 0⟩

section
variable (f : ∀ D, X.idx D → Y.idx D) (g : ∀ D, Y.idx D → Z.idx D)

@[simp] theorem ofFn_apply_apply (D i j) :
    ofFn f D i j = if f D j = i then 1 else 0 := rfl

theorem mul_ofFn (A : Y.Mat Z) (D i j) :
    (A * ofFn f) D i j = A D i (f D j) := by
  simp [Matrix.mul_apply]

theorem transpose_ofFn_mul (A : Z.Mat Y) (D i j) :
    ((ofFn f).transpose * A) D i j = A D (f D i) j := by
  simp [Matrix.mul_apply]

theorem ofFn_mul_ofFn :
    ofFn g * ofFn f = ofFn (fun D i => g D (f D i)) := by
  ext; rw [mul_ofFn]; rfl

theorem transpose_ofFn_mul_ofFn (hf : ∀ D, Function.Injective (f D)) :
    (ofFn f).transpose * ofFn f = 1 := by
  ext D i j
  rw [transpose_ofFn_mul]
  simp [Matrix.one_apply, (hf D).eq_iff, eq_comm]

theorem ofFn_tens_ofFn (g' : ∀ D, Z.idx D → W.idx D) :
    (ofFn f).tens (ofFn g') = ofFn (X:=X.tens Z) (fun D i => (f D i.1, g' D i.2)) := by
  ext D i j
  rcases i with ⟨i,i'⟩
  rcases j with ⟨j,j'⟩
  by_cases h : g' D j' = i' <;> simp [h]

end

section
variable (e : ∀ D, X.idx D ≃ Y.idx D) (e' : ∀ D, Y.idx D ≃ Z.idx D)

theorem reindex_eq_ofFn :
    reindex e = ofFn (fun D => e D) := rfl

@[simp] theorem reindex_apply_apply (D i j) :
    reindex e D i j = if e D j = i then 1 else 0 := rfl

theorem mul_reindex (A : Y.Mat Z) (D i j) :
    (A * reindex e) D i j = A D i (e D j) :=
  mul_ofFn (fun D => e D) A D i j

theorem reindex_mul (A : Z.Mat X) (D i j) :
    (reindex e * A) D i j = A D ((e D).symm i) j := by
  simp [Matrix.mul_apply, ← Equiv.eq_symm_apply]

@[simp] theorem transpose_reindex :
    (reindex e).transpose = reindex (fun D => (e D).symm) := by
  ext D i j
  rw [transpose_apply, Matrix.transpose_apply, reindex_apply_apply, reindex_apply_apply]
  exact if_congr ((Equiv.eq_symm_apply _).symm.trans eq_comm) rfl rfl

@[simp] theorem reindex_refl :
    reindex (fun D => Equiv.refl (X.idx D)) = 1 := by
  ext; simp [Matrix.one_apply, eq_comm]

theorem reindex_mul_reindex :
    reindex e' * reindex e = reindex (fun D => (e D).trans (e' D)) :=
  ofFn_mul_ofFn (fun D => e D) (fun D => e' D)

@[simp] theorem reindex_symm_mul_reindex :
    reindex (fun D => (e D).symm) * reindex e = 1 := by
  simp [reindex_mul_reindex]

@[simp] theorem reindex_mul_reindex_symm :
    reindex e * reindex (fun D => (e D).symm) = 1 := by
  simp [reindex_mul_reindex]

theorem reindex_tens_reindex (f : ∀ D, Z.idx D ≃ W.idx D) :
    (reindex e).tens (reindex f) = reindex (fun D => (e D).prodCongr (f D)) :=
  ofFn_tens_ofFn (fun D => e D) (fun D => f D)

end

def submatrix (A : X.Mat Y)
    (r : ∀ D, W.idx D → Y.idx D) (c : ∀ D, Z.idx D → X.idx D) : Z.Mat W :=
  ⟨fun D => (A D).submatrix (r D) (c D)⟩

section
variable (A : X.Mat Y) (r : ∀ D, W.idx D → Y.idx D) (c : ∀ D, Z.idx D → X.idx D)

@[simp] theorem submatrix_apply (D) :
    A.submatrix r c D = (A D).submatrix (r D) (c D) := rfl

theorem submatrix_eq :
    A.submatrix r c = (ofFn r).transpose * A * ofFn c := by
  ext
  rw [mul_ofFn, transpose_ofFn_mul]
  rfl

end

/-! ## Blocks -/

def fromCols (A : X.Mat Z) (B : Y.Mat Z) : (X.sum Y).Mat Z :=
  ⟨fun D => (A D).fromCols (B D)⟩

def fromRows (A : Z.Mat X) (B : Z.Mat Y) : Z.Mat (X.sum Y) :=
  ⟨fun D => (A D).fromRows (B D)⟩

@[simp] theorem fromCols_apply (A : X.Mat Z) (B : Y.Mat Z) (D) :
    A.fromCols B D = (A D).fromCols (B D) := rfl

@[simp] theorem fromRows_apply (A : Z.Mat X) (B : Z.Mat Y) (D) :
    A.fromRows B D = (A D).fromRows (B D) := rfl

@[simp] theorem transpose_fromCols (A : X.Mat Z) (B : Y.Mat Z) :
    (A.fromCols B).transpose = A.transpose.fromRows B.transpose :=
  ext fun D => Matrix.transpose_fromCols (A D) (B D)

@[simp] theorem transpose_fromRows (A : Z.Mat X) (B : Z.Mat Y) :
    (A.fromRows B).transpose = A.transpose.fromCols B.transpose :=
  ext fun D => Matrix.transpose_fromRows (A D) (B D)

theorem mul_fromCols (A : Z.Mat W) (B : X.Mat Z) (C : Y.Mat Z) :
    A * B.fromCols C = (A * B).fromCols (A * C) :=
  ext fun D => Matrix.mul_fromCols (A D) (B D) (C D)

theorem fromRows_mul (A : Z.Mat X) (B : Z.Mat Y) (C : W.Mat Z) :
    A.fromRows B * C = (A * C).fromRows (B * C) :=
  ext fun D => Matrix.fromRows_mul (A D) (B D) (C D)

theorem fromCols_mul_fromRows (A : X.Mat Z) (B : Y.Mat Z)
    (C : W.Mat X) (E : W.Mat Y) :
    A.fromCols B * C.fromRows E = A * C + B * E :=
  ext fun D => Matrix.fromCols_mul_fromRows (A D) (B D) (C D) (E D)

def inl (X Y : Space) : X.Mat (X.sum Y) := fromRows 1 0

def inr (X Y : Space) : Y.Mat (X.sum Y) := fromRows 0 1

def fst (X Y : Space) : (X.sum Y).Mat X := fromCols 1 0

def snd (X Y : Space) : (X.sum Y).Mat Y := fromCols 0 1

@[simp] theorem transpose_inl : (inl X Y).transpose = fst X Y := by simp [inl, fst]
@[simp] theorem transpose_inr : (inr X Y).transpose = snd X Y := by simp [inr, snd]
@[simp] theorem transpose_fst : (fst X Y).transpose = inl X Y := by simp [inl, fst]
@[simp] theorem transpose_snd : (snd X Y).transpose = inr X Y := by simp [inr, snd]

theorem inl_eq_ofFn : inl X Y = ofFn (fun _ => Sum.inl) := by
  ext D i j
  cases i <;> simp [inl, Matrix.one_apply, eq_comm]

theorem inr_eq_ofFn : inr X Y = ofFn (fun _ => Sum.inr) := by
  ext D i j
  cases i <;> simp [inr, Matrix.one_apply, eq_comm]

@[simp] theorem fromCols_mul_inl (A : X.Mat Z) (B : Y.Mat Z) :
    A.fromCols B * inl X Y = A := by
  simp [inl, fromCols_mul_fromRows]

@[simp] theorem fromCols_mul_inr (A : X.Mat Z) (B : Y.Mat Z) :
    A.fromCols B * inr X Y = B := by
  simp [inr, fromCols_mul_fromRows]

@[simp] theorem fst_mul_fromRows (A : Z.Mat X) (B : Z.Mat Y) :
    fst X Y * A.fromRows B = A := by
  simp [fst, fromCols_mul_fromRows]

@[simp] theorem snd_mul_fromRows (A : Z.Mat X) (B : Z.Mat Y) :
    snd X Y * A.fromRows B = B := by
  simp [snd, fromCols_mul_fromRows]

@[simp] theorem fst_mul_inl : fst X Y * inl X Y = 1 := by simp [fst]
@[simp] theorem fst_mul_inr : fst X Y * inr X Y = 0 := by simp [fst]
@[simp] theorem snd_mul_inl : snd X Y * inl X Y = 0 := by simp [snd]
@[simp] theorem snd_mul_inr : snd X Y * inr X Y = 1 := by simp [snd]

@[simp] theorem fromCols_inl_inr :
    (inl X Y).fromCols (inr X Y) = 1 := by
  ext D i j
  cases i <;> cases j <;> simp [inl, inr, Matrix.one_apply]

@[simp] theorem fromRows_fst_snd :
    (fst X Y).fromRows (snd X Y) = 1 := by
  rw [← transpose_inl, ← transpose_inr, ← transpose_fromCols]; simp

theorem fromCols_eq (A : X.Mat Z) (B : Y.Mat Z) :
    A.fromCols B = A * fst X Y + B * snd X Y := by
  rw [← fromCols_mul_fromRows]; simp

theorem fromRows_eq (A : Z.Mat X) (B : Z.Mat Y) :
    A.fromRows B = inl X Y * A + inr X Y * B := by
  rw [← fromCols_mul_fromRows]; simp

@[simp] theorem inl_fst_add_inr_snd :
    inl X Y * fst X Y + inr X Y * snd X Y = 1 := by
  rw [← fromCols_eq]; simp

/-! ## Tensor structural maps -/

abbrev unitLeft (X : Space) : (Space.unit.tens X).Mat X :=
  reindex (fun _ => Equiv.punitProd _)

abbrev unitRight (X : Space) : (X.tens Space.unit).Mat X :=
  reindex (fun _ => Equiv.prodPUnit _)

abbrev assoc (X Y Z : Space) :
    ((X.tens Y).tens Z).Mat (X.tens (Y.tens Z)) :=
  reindex (fun _ => Equiv.prodAssoc _ _ _)

abbrev braid (X Y : Space) : (X.tens Y).Mat (Y.tens X) :=
  reindex (fun _ => Equiv.prodComm _ _)

theorem unitLeft_natural (A : X.Mat Y) :
    unitLeft Y * (1 : Space.unit.Mat unit).tens A = A * unitLeft X := by
  ext D i j
  rcases j with ⟨⟨⟩,j⟩
  rw [unitLeft,unitLeft,reindex_mul,mul_reindex,tens_apply_apply,one_apply,Matrix.one_apply,ite_eq_left (by rfl)]
  exact _root_.one_mul _

theorem unitRight_natural (A : X.Mat Y) :
    unitRight Y * A.tens (1 : Space.unit.Mat unit) = A * unitRight X := by
  ext D i j
  rcases j with ⟨j,⟨⟩⟩
  rw [unitRight,unitRight,reindex_mul,mul_reindex,tens_apply_apply,one_apply,Matrix.one_apply,ite_eq_left (by rfl)]
  exact _root_.mul_one _

theorem assoc_natural (A : X.Mat Y) (B : Z.Mat W) (C : U.Mat V) :
    assoc Y W V * (A.tens B).tens C = A.tens (B.tens C) * assoc X Z U := by
  ext
  rw [assoc,assoc,reindex_mul,mul_reindex]
  simp only [tens_apply_apply]
  exact _root_.mul_assoc ..

theorem braid_natural (A : X.Mat Y) (B : Z.Mat W) :
    braid Y W * A.tens B = B.tens A * braid X Z := by
  ext
  rw [braid,braid,reindex_mul,mul_reindex,tens_apply_apply,tens_apply_apply]
  exact mul_comm ..

theorem scalar_tens_via_unitLeft (A : X.Mat Y) :
    unitLeft Y * (scalar unit s).tens A = (s • A) * unitLeft X := by
  rw [scalar,smul_tens,mul_smul,unitLeft_natural,smul_mul]

theorem tens_scalar_via_unitRight (A : X.Mat Y) :
    unitRight Y * A.tens (scalar unit s) = (s • A) * unitRight X := by
  rw [scalar,tens_smul,mul_smul,unitRight_natural,smul_mul]

end OAI.NumberTheory.BSD.Lit.Space.Mat

end
end
