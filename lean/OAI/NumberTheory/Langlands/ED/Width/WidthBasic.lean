module

public import OAI.NumberTheory.Langlands.ED.Width
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Basic operations on widths -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Width

open Matrix

noncomputable section

variable {d d' d'' K R : Type} [CommRing K] [StarRing K]
  [CommRing R] [Algebra R K] [Star R] [TrivialStar R] [StarModule R K]

lemma ext {W V : Width d K} (h : ∀ i j, W.val i j = V.val i j) : W = V :=
  Subtype.ext (Matrix.ext h)

lemma sq_val (x : d → K) : (sq x).val = vecMulVec (star x) x := rfl

@[simp] lemma sq_zero : sq (0 : d → K) = 0 := by
  apply ext
  simp

@[simp] lemma sq_neg (x : d → K) : sq (-x) = sq x := by
  apply ext
  simp

lemma sq_smul (a : R) (x : d → K) : sq (a • x) = (a ^ 2) • sq x := by
  apply ext
  simp [mul_smul, pow_two]

lemma sq_add_add_sq_sub (x y : d → K) :
    sq (x + y) + sq (x - y) = sq x + sq x + sq y + sq y := by
  apply ext
  intros
  simp
  ring

section Pull

variable [Fintype d]

lemma pull_val (W : Width d K) (T : Matrix d d' K) :
    (W.pull T).val = Tᴴ * W.val * T := rfl

@[simp] lemma pull_one [DecidableEq d] (W : Width d K) : W.pull 1 = W := by
  apply Subtype.ext
  simp [pull_val]

lemma pull_mul [Fintype d'] (W : Width d K) (T : Matrix d d' K) (T' : Matrix d' d'' K) :
    W.pull (T * T') = (W.pull T).pull T' := by
  apply Subtype.ext
  simp [pull_val, Matrix.mul_assoc]

@[simp] lemma sq_pull (x : d → K) (T : Matrix d d' K) :
    (sq x).pull T = sq (x ᵥ* T) := by
  apply Subtype.ext
  rw [pull_val, sq_val, sq_val, mul_vecMulVec, vecMulVec_mul, star_vecMul]

@[simp] lemma zero_pull (T : Matrix d d' K) : (0 : Width d K).pull T = 0 := by
  apply Subtype.ext
  simp [pull_val]

@[simp] lemma add_pull (W V : Width d K) (T : Matrix d d' K) :
    (W + V).pull T = W.pull T + V.pull T := by
  apply Subtype.ext
  simp [pull_val, Matrix.mul_add, Matrix.add_mul]

@[simp] lemma smul_pull (a : R) (W : Width d K) (T : Matrix d d' K) :
    (a • W).pull T = a • W.pull T := by
  apply Subtype.ext
  simp [pull_val]

variable (R) in
/-- Pullback is linear in the width. -/
def pullLinear (T : Matrix d d' K) : Width d K →ₗ[R] Width d' K where
  toFun W := W.pull T
  map_add' W V := add_pull W V T
  map_smul' a W := smul_pull a W T

lemma pullLinear_apply (T : Matrix d d' K) (W : Width d K) :
    pullLinear R T W = W.pull T := rfl

end Pull

section Sum

@[simp] lemma sum_val (W : Width d K) (V : Width d' K) :
    (W.sum V).val = fromBlocks W.val 0 0 V.val := rfl

@[simp] lemma sum_zero_zero : (0 : Width d K).sum (0 : Width d' K) = 0 := by
  apply Subtype.ext
  simp

lemma sum_add (W W' : Width d K) (V V' : Width d' K) :
    (W + W').sum (V + V') = W.sum V + W'.sum V' := by
  apply ext
  rintro (_ | _) (_ | _) <;> simp

lemma sum_sub (W W' : Width d K) (V V' : Width d' K) :
    (W - W').sum (V - V') = W.sum V - W'.sum V' := by
  apply ext
  rintro (_ | _) (_ | _) <;> simp

lemma sum_smul (a : R) (W : Width d K) (V : Width d' K) :
    (a • W).sum (a • V) = a • W.sum V := by
  apply ext
  rintro (_ | _) (_ | _) <;> simp

variable (R) in
/-- Direct sum is linear. -/
def sumLinear : (Width d K × Width d' K) →ₗ[R] Width (d ⊕ d') K where
  toFun p := p.1.sum p.2
  map_add' _ _ := sum_add ..
  map_smul' _ _ := sum_smul ..

lemma sumLinear_apply (p : Width d K × Width d' K) :
    sumLinear R p = p.1.sum p.2 := rfl

lemma sum_eq_add (W : Width d K) (V : Width d' K) :
    W.sum V = W.sum 0 + (0 : Width d K).sum V := by rw [← sum_add, add_zero, zero_add]

lemma sum_pull_fromRows [Fintype d] [Fintype d'] (W : Width d K) (V : Width d' K)
    (T : Matrix d d'' K) (T' : Matrix d' d'' K) :
    (W.sum V).pull (fromRows T T') = W.pull T + V.pull T' := by
  apply Subtype.ext
  simp [pull_val, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]

lemma sum_pull_fromBlocks [Fintype d] [Fintype d'] (W : Width d K) (V : Width d' K)
    {d''' : Type} (T : Matrix d d'' K) (T' : Matrix d' d''' K) :
    (W.sum V).pull (fromBlocks T 0 0 T') = (W.pull T).sum (V.pull T') := by
  apply Subtype.ext
  simp [pull_val, fromBlocks_conjTranspose, fromBlocks_multiply]

lemma pull_fst [Fintype d] [DecidableEq d] (W : Width d K) :
    W.pull (fromCols 1 (0 : Matrix d d' K)) = W.sum 0 := by
  apply Subtype.ext
  rw [pull_val, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul, fromRows_mul_fromCols]
  simp

lemma pull_snd [Fintype d] [DecidableEq d] (W : Width d K) :
    W.pull (fromCols (0 : Matrix d d' K) 1) = (0 : Width d' K).sum W := by
  apply Subtype.ext
  rw [pull_val, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul, fromRows_mul_fromCols]
  simp

end Sum

section Diagonal

open scoped Classical

lemma diag_val [DecidableEq d] (x : d → ℚ) :
    (diag x).val = diagonal (fun i => (x i : GaussRat)) := by
  unfold diag
  congr!

@[simp] lemma diag_add (x y : d → ℚ) : diag (x + y) = diag x + diag y := by
  apply ext
  simp [diag_val, diagonal_apply]
  intro i j
  split <;> simp

@[simp] lemma diag_smul (q : ℚ) (x : d → ℚ) : diag (q • x) = q • diag x := by
  apply ext
  simp [diag_val, diagonal_apply, Rat.smul_def]

@[simp] lemma diag_one [Fintype d] [DecidableEq d] : diag (1 : d → ℚ) = 1 := by
  apply ext
  simp [diag_val, diagonal_apply, Matrix.one_apply]

end Diagonal

@[simp] lemma diag_zero : diag (0 : d → ℚ) = 0 := by
  classical
  apply ext
  simp [diag_val]

/-- Linear diagonal. -/
def diagLinear : (d → ℚ) →ₗ[ℚ] Width d where
  toFun := diag
  map_add' := diag_add
  map_smul' := diag_smul

lemma diagLinear_apply (x : d → ℚ) : diagLinear x = diag x := rfl

lemma sq_single_one [DecidableEq d] (i : d) :
    sq (Pi.single i 1 : d → GaussRat) = diag (Pi.single i 1) := by
  apply ext
  intro j k
  simp [diag_val, diagonal_apply, Pi.single_apply]
  split_ifs <;> simp_all

lemma sum_sq_single_one [Fintype d] [DecidableEq d] :
    ∑ i : d, sq (Pi.single i 1 : d → GaussRat) = 1 := by
  simp only [sq_single_one, ← diagLinear_apply, ← map_sum]
  have h : ∑ i : d, (Pi.single i 1 : d → ℚ) = 1 := by
    ext
    simp [Pi.single_apply]
  rw [h, diagLinear_apply, diag_one]

section Complex

@[simp] lemma complex_val (W : Width d) : W.complex.val = W.val.map GaussRat.toComplex := rfl

@[simp] lemma complex_zero : (0 : Width d).complex = 0 := ext (by simp)

@[simp] lemma complex_add (W V : Width d) : (W + V).complex = W.complex + V.complex :=
  ext (by simp)

@[simp] lemma complex_smul (q : ℚ) (W : Width d) : (q • W).complex = q • W.complex :=
  ext (by simp [Rat.smul_def])

/-- Extension is rational linear. -/
def complexLinear : Width d →ₗ[ℚ] Width d ℂ where
  toFun := complex
  map_add' := complex_add
  map_smul' := complex_smul

lemma complexLinear_apply (W : Width d) : complexLinear W = W.complex := rfl

lemma complex_injective : Function.Injective (complex (d := d)) := by
  intro W V h
  have h' := congrArg Subtype.val h
  simp only [complex_val] at h'
  exact Subtype.ext (Matrix.map_injective GaussRat.toComplex.injective h')

@[simp] lemma complex_sub (W V : Width d) : (W - V).complex = W.complex - V.complex :=
  map_sub complexLinear W V

@[simp] lemma complex_one [Fintype d] [DecidableEq d] : (1 : Width d).complex = 1 :=
  ext (by simp [Matrix.one_apply])

@[simp] lemma complex_sq (x : d → GaussRat) : (sq x).complex = sq (GaussRat.toComplex ∘ x) :=
  ext (by simp)

lemma complex_pull [Fintype d] (W : Width d) (T : Matrix d d' GaussRat) :
    (W.pull T).complex = W.complex.pull (T.map GaussRat.toComplex) := by
  apply ext
  simp [pull_val, Matrix.mul_apply]

lemma complex_sum (W : Width d) (V : Width d') :
    (W.sum V).complex = W.complex.sum V.complex := by
  apply ext
  rintro (_ | _) (_ | _) <;> simp

end Complex

section Integral

@[simp] lemma ofInt_val (W : Width d GaussianInt) : W.ofInt.val = W.val.map GaussRat.ofInt := rfl

@[simp] lemma ofInt_zero : (0 : Width d GaussianInt).ofInt = 0 := ext (by simp)

@[simp] lemma ofInt_add (W V : Width d GaussianInt) :
    (W + V).ofInt = W.ofInt + V.ofInt := ext (by simp)

/-- Inclusion of Gaussian integer widths. -/
def ofIntHom : Width d GaussianInt →+ Width d where
  toFun := ofInt
  map_zero' := ofInt_zero
  map_add' := ofInt_add

lemma ofIntHom_apply (W : Width d GaussianInt) : ofIntHom W = W.ofInt := rfl

lemma ofInt_injective : Function.Injective (ofInt (d := d)) := by
  intro W V h
  have h' := congrArg Subtype.val h
  simp only [ofInt_val] at h'
  exact Subtype.ext (Matrix.map_injective GaussRat.ofInt_injective h')

@[simp] lemma ofInt_sq (x : d → GaussianInt) : (sq x).ofInt = sq (GaussRat.ofInt ∘ x) :=
  ext (by simp)

lemma ofInt_pull [Fintype d] (W : Width d GaussianInt) (T : Matrix d d' GaussianInt) :
    (W.pull T).ofInt = W.ofInt.pull (T.map GaussRat.ofInt) := by
  apply ext
  simp [pull_val, Matrix.mul_apply]

end Integral

end

end OAI.NumberTheory.Langlands.ED.Width
