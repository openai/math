module

public import Mathlib.Data.Matrix.Mul

/-! # Cutting and stacking row prefixes

We allow asking for any number of rows (padding by zero) to keep
types simple; the jet-prefix use will in fact restrict to lengths
at most the matrix size.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM

variable {m n : ℕ} {R ι κ τ : Type*}

section
variable [Zero R]

def cutRows (k : ℕ) (M : Matrix (Fin n) κ R) : Matrix (Fin k) κ R :=
  Matrix.of fun i j => if h : i.val < n then M ⟨i.val,h⟩ j else 0

variable (k : ℕ) (M : Matrix (Fin n) κ R)

lemma cutRows_apply (i : Fin k) (j : κ) :
    cutRows k M i j = if h : i.val < n then M ⟨i.val,h⟩ j else 0 := rfl

variable {k}

lemma cutRows_apply_lt (i : Fin k) (j : κ) (h : i.val < n) :
    cutRows k M i j = M ⟨i.val,h⟩ j := dite_eq_left h

lemma cutRows_apply_le (h : k ≤ n) (i : Fin k) (j : κ) :
    cutRows k M i j = M (i.castLE h) j :=
  cutRows_apply_lt M i j (i.isLt.trans_le h)

@[simp] lemma cutRows_self : cutRows n M = M := by
  ext i j
  exact cutRows_apply_lt M i j i.isLt

lemma cutRows_cutRows (h : k ≤ m) :
    cutRows k (cutRows m M) = cutRows k M := by
  ext i j
  rw [cutRows_apply_le _ h]
  rfl

end

section
variable [NonUnitalNonAssocSemiring R] [Fintype κ] (k : ℕ) (M : Matrix (Fin n) κ R)

lemma cutRows_mulVec (x : κ → R) (i : Fin k) :
    (cutRows k M).mulVec x i = if h : i.val < n then M.mulVec x ⟨i.val,h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, cutRows_apply]
  split <;> simp_all

variable {k}

lemma cutRows_mulVec_le (x : κ → R) (h : k ≤ n) (i : Fin k) :
    (cutRows k M).mulVec x i = M.mulVec x (i.castLE h) := by
  rw [cutRows_mulVec, dite_eq_left (i.isLt.trans_le h)]
  rfl

lemma cutRows_mulVec_zero_iff (x : κ → R) :
    (cutRows k M).mulVec x = 0 ↔ ∀ i : Fin n, i.val < k → M.mulVec x i = 0 := by
  constructor
  · intro h i hi
    have := congrFun h ⟨i,hi⟩
    rw [cutRows_mulVec, dite_eq_left (show _ from i.isLt)] at this
    exact this
  · intro h
    ext i
    rw [cutRows_mulVec]
    split
    · exact h _ i.isLt
    · rfl

variable (k)

lemma cutRows_mul (N : Matrix κ τ R) :
    cutRows k M * N = cutRows k (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, cutRows_apply]
  split <;> simp_all

end

/-- Stack the respective prefixes. -/
def stackRows [Zero R] (k : ι → ℕ) (M : ι → Matrix (Fin n) κ R) :
    Matrix ((i : ι) × Fin (k i)) κ R :=
  Matrix.of fun i => cutRows (k i.1) (M i.1) i.2

variable (k : ι → ℕ) (M : ι → Matrix (Fin n) κ R)

lemma stackRows_apply [Zero R] (i : (a : ι) × Fin (k a)) (j : κ) :
    stackRows k M i j = cutRows (k i.1) (M i.1) i.2 j := rfl

variable [NonUnitalNonAssocSemiring R] [Fintype κ]

lemma stackRows_mulVec (x : κ → R) (i : (a : ι) × Fin (k a)) :
    (stackRows k M).mulVec x i = (cutRows (k i.1) (M i.1)).mulVec x i.2 := rfl

lemma stackRows_mulVec_zero_iff (x : κ → R) :
    (stackRows k M).mulVec x = 0 ↔
      ∀ i, (cutRows (k i) (M i)).mulVec x = 0 :=
  ⟨fun h i => funext fun j => congrFun h ⟨i,j⟩,
   fun h => funext fun i => congrFun (h i.1) i.2⟩

lemma stackRows_mul (N : Matrix κ τ R) :
    stackRows k M * N = stackRows k (fun i => M i * N) := by
  ext i j
  exact congrArg (fun m => m i.2 j) (cutRows_mul (k i.1) (M i.1) N)

end OAI.NumberTheory.BSD.RADCOM
