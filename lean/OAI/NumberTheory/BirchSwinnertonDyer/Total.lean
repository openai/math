module

public import OAI.NumberTheory.BirchSwinnertonDyer.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting

/-!
# Total matrices

The square-zero operator on a direct sum folding up a three-term sequence.
All matrices on columns. Block association to right.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Matrix
open _root_.Matrix
variable {m n k m' n' k' R : Type*} [Ring R]

/-- Total differential. -/
def delta (i : Matrix n m R) (p : Matrix k n R) : Matrix (m ⊕ n ⊕ k) (m ⊕ n ⊕ k) R :=
  fromBlocks 0 0 (fromRows i 0) (fromBlocks 0 0 p 0)

/-- Total contraction. -/
def codlt (r : Matrix m n R) (s : Matrix n k R) : Matrix (m ⊕ n ⊕ k) (m ⊕ n ⊕ k) R :=
  fromBlocks 0 (fromCols r 0) 0 (fromBlocks 0 s 0 0)

theorem delta_map (i : Matrix n m R) (p : Matrix k n R) {S : Type*} [Ring S] (f : R →+* S) :
    (delta i p).map f = delta (i.map f) (p.map f) := by
  simp [delta, fromBlocks_map, fromRows_map, Matrix.map_zero _ (map_zero _)]

@[simp] theorem castInt_delta (i : Matrix n m ℤ) (p : Matrix k n ℤ) :
    (delta i p).castInt R = delta (i.castInt _) (p.castInt _) :=
  delta_map ..

@[simp] theorem delta_transpose (i : Matrix n m R) (p : Matrix k n R) :
    (delta i p)ᵀ = codlt iᵀ pᵀ := by
  simp [delta, codlt, fromBlocks_transpose, transpose_fromRows]

variable [Fintype m] [Fintype n] [Fintype k]

theorem delta_square {i : Matrix n m R} {p : Matrix k n R} (h : p * i = 0) :
    delta i p * delta i p = 0 := by
  simp [delta, fromBlocks_multiply, fromBlocks_mul_fromRows, h]

theorem codlt_square {r : Matrix m n R} {s : Matrix n k R} (h : r * s = 0) :
    codlt r s * codlt r s = 0 := by
  simp [codlt, fromBlocks_multiply, fromCols_mul_fromBlocks, h]

theorem delta_naturality [Fintype m'] [Fintype n'] [Fintype k']
    {i : Matrix n m R} {p : Matrix k n R} {i' : Matrix n' m' R} {p' : Matrix k' n' R}
    {a : Matrix m' m R} {b : Matrix n' n R} {c : Matrix k' k R}
    (hi : b * i = i' * a) (hp : c * p = p' * b) :
    (fromBlocks a 0 0 (fromBlocks b 0 0 c)) * (delta i p) =
    (delta i' p') * (fromBlocks a 0 0 (fromBlocks b 0 0 c)) := by
  simp [delta, fromBlocks_multiply, fromBlocks_mul_fromRows, fromRows_mul, hi, hp]

theorem codlt_naturality [Fintype m'] [Fintype n'] [Fintype k']
    {r : Matrix m n R} {s : Matrix n k R} {r' : Matrix m' n' R} {s' : Matrix n' k' R}
    {a : Matrix m' m R} {b : Matrix n' n R} {c : Matrix k' k R}
    (hr : a * r = r' * b) (hs : b * s = s' * c) :
    (fromBlocks a 0 0 (fromBlocks b 0 0 c)) * (codlt r s) =
    (codlt r' s') * (fromBlocks a 0 0 (fromBlocks b 0 0 c)) := by
  simp [codlt, fromBlocks_multiply, fromCols_mul_fromBlocks, mul_fromCols, hr, hs]

variable [DecidableEq m] [DecidableEq n] [DecidableEq k]
  {i : Matrix n m R} {p : Matrix k n R}

namespace Splitting
variable (e : Splitting i p)

abbrev contractDelta : Matrix (m ⊕ n ⊕ k) (m ⊕ n ⊕ k) R :=
  codlt e.r e.s

theorem contractDelta_sq : e.contractDelta * e.contractDelta = 0 :=
  codlt_square e.rs

theorem contractDelta_spec :
    delta i p * e.contractDelta + e.contractDelta * delta i p = 1 := by
  unfold delta contractDelta codlt
  simp only [fromBlocks_multiply, fromCols_mul_fromRows, fromRows_mul_fromCols,
    fromCols_mul_fromBlocks, fromBlocks_mul_fromRows]
  simp [fromBlocks_add, fromBlocks_one]

end Matrix.Splitting

namespace BSD.P4.Coeff
open CategoryTheory

abbrev total (A B C : Coeff) : Coeff := A.sum (B.sum C)

section
variable {A B C : Coeff}

@[simps]
def delta (i : A ⟶ B) (p : B ⟶ C) : total A B C ⟶ total A B C :=
  ⟨Matrix.delta i.matrix p.matrix, by
    intro ℓ g
    rw [Matrix.castInt_delta, sum_act, sum_act]
    exact Matrix.delta_naturality (i.act ℓ g) (p.act ℓ g)⟩

theorem delta_sq {i : A ⟶ B} {p : B ⟶ C} (h : i ≫ p = 0) :
    delta i p ≫ delta i p = 0 :=
  hom_ext (Matrix.delta_square (congrArg Hom.matrix h))

theorem delta_naturality {A' B' C' : Coeff}
    {i : A ⟶ B} {p : B ⟶ C} {i' : A' ⟶ B'} {p' : B' ⟶ C'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    (hi : i ≫ b = a ≫ i') (hp : p ≫ c = b ≫ p') :
    delta i p ≫ a.sum (b.sum c) = a.sum (b.sum c) ≫ delta i' p' :=
  hom_ext (Matrix.delta_naturality (congrArg Hom.matrix hi) (congrArg Hom.matrix hp))

end

namespace Total
variable (A B C : Coeff)

def in0 : A ⟶ total A B C := inl _ _
def in1 : B ⟶ total A B C := inl _ _ ≫ inr _ _
def in2 : C ⟶ total A B C := inr _ _ ≫ inr _ _

def out0 : total A B C ⟶ A := fst _ _
def out1 : total A B C ⟶ B := snd _ _ ≫ fst _ _
def out2 : total A B C ⟶ C := snd _ _ ≫ snd _ _

@[reassoc (attr := simp)]
theorem in0_out0 : in0 A B C ≫ out0 A B C = 𝟙 _ := by simp [in0, out0]

@[reassoc (attr := simp)]
theorem in0_out1 : in0 A B C ≫ out1 A B C = 0 := by simp [in0, out1]

@[reassoc (attr := simp)]
theorem in0_out2 : in0 A B C ≫ out2 A B C = 0 := by simp [in0, out2]

@[reassoc (attr := simp)]
theorem in1_out0 : in1 A B C ≫ out0 A B C = 0 := by simp [in1, out0]

@[reassoc (attr := simp)]
theorem in1_out1 : in1 A B C ≫ out1 A B C = 𝟙 _ := by simp [in1, out1]

@[reassoc (attr := simp)]
theorem in1_out2 : in1 A B C ≫ out2 A B C = 0 := by simp [in1, out2]

@[reassoc (attr := simp)]
theorem in2_out0 : in2 A B C ≫ out0 A B C = 0 := by simp [in2, out0]

@[reassoc (attr := simp)]
theorem in2_out1 : in2 A B C ≫ out1 A B C = 0 := by simp [in2, out1]

@[reassoc (attr := simp)]
theorem in2_out2 : in2 A B C ≫ out2 A B C = 𝟙 _ := by simp [in2, out2]

variable {A B C} (i : A ⟶ B) (p : B ⟶ C)

theorem delta_eq :
    delta i p =
      out0 A B C ≫ i ≫ in1 A B C +
      out1 A B C ≫ p ≫ in2 A B C := by
  unfold out0 out1 in1 in2
  apply hom_ext
  simp only [delta_matrix, add_matrix, comp_matrix, inl_matrix, inr_matrix,
    fst_matrix, snd_matrix]
  simp -index only [Matrix.fromRows_mul, Matrix.mul_fromCols,
    Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero]
  apply Matrix.ext
  rintro (_|_|_) (_|_|_) <;> simp [Matrix.delta]

@[reassoc (attr := simp)]
theorem in0_delta : in0 _ _ _ ≫ delta i p = i ≫ in1 _ _ _ := by simp [delta_eq]

@[reassoc (attr := simp)]
theorem in1_delta : in1 _ _ _ ≫ delta i p = p ≫ in2 _ _ _ := by simp [delta_eq]

@[reassoc (attr := simp)]
theorem in2_delta : in2 _ _ _ ≫ delta i p = 0 := by simp [delta_eq]

@[reassoc (attr := simp)]
theorem delta_out0 : delta i p ≫ out0 _ _ _ = 0 := by simp [delta_eq]

@[reassoc (attr := simp)]
theorem delta_out1 : delta i p ≫ out1 _ _ _ = out0 _ _ _ ≫ i := by simp [delta_eq]

@[reassoc (attr := simp)]
theorem delta_out2 : delta i p ≫ out2 _ _ _ = out1 _ _ _ ≫ p := by simp [delta_eq]

end BSD.P4.Coeff.Total

end OAI.NumberTheory.BirchSwinnertonDyer
