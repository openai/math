module
public import OAI.NumberTheory.BSD.C02.Slot
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Matrix
open scoped Classical Kronecker

namespace Card

variable {l m n l' m' n' : Type}

/-- Has a right inverse. Factoring specification to avoid choice of decidable equality. -/
def Wide [Fintype n] (X : Matrix m n ℚ) : Prop :=
  ∀ k : Type, ∀ Y : Matrix m k ℚ, ∃ Z : Matrix n k ℚ, X * Z = Y

namespace Wide

variable [Fintype n]

theorem iff [Fintype m] [DecidableEq m] {X : Matrix m n ℚ} :
    Wide X ↔ ∃ Y : Matrix n m ℚ, X * Y = 1 := by
  constructor
  · exact fun h => h _ 1
  · rintro ⟨Y, hY⟩ k Z
    exact ⟨Y * Z, by rw [← Matrix.mul_assoc, hY, Matrix.one_mul]⟩

@[simp] theorem one [DecidableEq n] : Wide (1 : Matrix n n ℚ) :=
  fun _ Y => ⟨Y, Matrix.one_mul Y⟩

theorem mul [Fintype l] {X : Matrix m l ℚ} {Y : Matrix l n ℚ}
    (hx : Wide X) (hy : Wide Y) : Wide (X * Y) := by
  intro k M
  obtain ⟨y, rfl⟩ := hx k M
  obtain ⟨z, rfl⟩ := hy k y
  exact ⟨z, Matrix.mul_assoc ..⟩

theorem of_mul [Fintype l] {X : Matrix m l ℚ} {Y : Matrix l n ℚ}
    (h : Wide (X * Y)) : Wide X := by
  intro k M
  obtain ⟨z, rfl⟩ := h k M
  exact ⟨_, (Matrix.mul_assoc ..).symm⟩

variable [Fintype n'] {X : Matrix m n ℚ} {X' : Matrix m' n' ℚ}

theorem cols_left (h : Wide X) (Y : Matrix m n' ℚ) : Wide (X.fromCols Y) := by
  intro k M
  obtain ⟨z, rfl⟩ := h k M
  exact ⟨fromRows z 0, by rw [fromCols_mul_fromRows, Matrix.mul_zero, add_zero]⟩

variable [Fintype m] [Fintype m']

theorem block (h : Wide X) (h' : Wide X') : Wide (fromBlocks X 0 0 X') := by
  obtain ⟨Y, hy⟩ := iff.mp h
  obtain ⟨Y', hy'⟩ := iff.mp h'
  refine iff.mpr ⟨fromBlocks Y 0 0 Y', ?_⟩
  simp [fromBlocks_multiply, hy, hy', fromBlocks_one]

theorem submatrix (h : Wide X) (p : m' ≃ m) (q : n' ≃ n) :
    Wide (X.submatrix p q) := by
  obtain ⟨Y, hy⟩ := iff.mp h
  refine iff.mpr ⟨Y.submatrix q p, ?_⟩
  rw [submatrix_mul_equiv, hy, submatrix_one_equiv]

theorem kron (h : Wide X) (h' : Wide X') : Wide (X ⊗ₖ X') := by
  obtain ⟨Y, hy⟩ := iff.mp h
  obtain ⟨Y', hy'⟩ := iff.mp h'
  refine iff.mpr ⟨Y ⊗ₖ Y', ?_⟩
  rw [← mul_kronecker_mul, hy, hy', one_kronecker_one]

end Wide
end Card

structure Card (A B : Slot) where
  C : Slot
  coef : Matrix (A × B) C ℚ
  score : C → ℝ

variable {A B A' B' : Slot}

namespace Card

def Full (x : Card A B) : Prop := Wide x.coef

/-- Relative to two center alphabets, support in the affordable score pairs. -/
def Low (y x : Card A B) (M : Matrix y.C x.C ℚ) : Prop :=
  ∀ i j, M i j ≠ 0 → x.score j ≤ y.score i

instance : Preorder (Card A B) where
  le x y := ∃ M, y.coef * M = x.coef ∧ y.Low x M
  le_refl x := by
    refine ⟨1, Matrix.mul_one _, ?_⟩
    intro i j h
    by_cases e : i = j
    · exact e ▸ le_rfl
    · exact (h (one_apply_ne e)).elim
  le_trans x y z := by
    rintro ⟨M, hm, lm⟩ ⟨N, hn, ln⟩
    refine ⟨N * M, by rw [← Matrix.mul_assoc, hn, hm], ?_⟩
    intro i j h
    rw [Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (lm k j (right_ne_zero_of_mul hk)).trans (ln i k (left_ne_zero_of_mul hk))

theorem Full.mono {x y : Card A B} (h : x.Full) (e : x ≤ y) : y.Full := by
  obtain ⟨M, hm, _⟩ := e
  exact Wide.of_mul (Y := M) (by rw [hm]; exact h)

def origin (A B : Slot) : Card A B where
  C := A * B
  coef := (1 : Matrix (A × B) (A × B) ℚ)
  score := fun _ => 0

def shift (x : Card A B) (s : ℝ) : Card A B where
  C := x.C
  coef := x.coef
  score := fun i => x.score i + s

def act (x : Card A B) (M : Matrix A' A ℚ) : Card A' B where
  C := x.C
  coef := (M ⊗ₖ (1 : Matrix B B ℚ)) * x.coef
  score := x.score

def reix (x : Card A B) (a : A ≃ A') (b : B ≃ B') : Card A' B' where
  C := x.C
  coef := x.coef.submatrix (Equiv.prodCongr a.symm b.symm) id
  score := x.score

def switch (x y : Card A B) : Card A B where
  C := x.C + y.C
  coef := x.coef.fromCols y.coef
  score := Sum.elim x.score y.score

def sum (x : Card A B) (y : Card A' B) : Card (A+A') B where
  C := x.C + y.C
  coef := (fromBlocks x.coef 0 0 y.coef).submatrix (Equiv.sumProdDistrib _ _ _) id
  score := Sum.elim x.score y.score

def prod (x : Card A B) (y : Card A' B') : Card (A*A') (B*B') where
  C := x.C * y.C
  coef := (x.coef ⊗ₖ y.coef).submatrix (Equiv.prodProdProdComm _ _ _ _) id
  score := fun ij => x.score ij.1 + y.score ij.2

def reps (x : Card A B) (D : Slot) : Card (D*A) B where
  C := D * x.C
  coef := ((1 : Matrix D D ℚ) ⊗ₖ x.coef).submatrix (Equiv.prodAssoc _ _ _) id
  score := fun di => x.score di.2

theorem full_origin (A B : Slot) : (origin A B).Full :=
  Wide.one (n := A × B)

variable {x : Card A B}

theorem Full.shift (h : x.Full) (s : ℝ) : (x.shift s).Full := h

theorem Full.act (h : x.Full) {M : Matrix A' A ℚ} (hm : Wide M) : (x.act M).Full :=
  (hm.kron Wide.one).mul h

theorem Full.reix (h : x.Full) (a : A ≃ A') (b : B ≃ B') : (x.reix a b).Full :=
  Wide.submatrix h (Equiv.prodCongr a.symm b.symm) (Equiv.refl _)

theorem Full.switch (h : x.Full) (y : Card A B) : (x.switch y).Full :=
  Wide.cols_left h y.coef

theorem Full.sum (h : x.Full) {y : Card A' B} (k : y.Full) : (x.sum y).Full :=
  (Wide.block h k).submatrix (Equiv.sumProdDistrib _ _ _) (Equiv.refl _)

theorem Full.prod (h : x.Full) {y : Card A' B'} (k : y.Full) : (x.prod y).Full :=
  (Wide.kron h k).submatrix (Equiv.prodProdProdComm _ _ _ _) (Equiv.refl _)

theorem Full.reps (h : x.Full) (D : Slot) : (x.reps D).Full :=
  ((Wide.one (n := D)).kron h).submatrix (Equiv.prodAssoc _ _ _) (Equiv.refl _)

end Card

/-- Comparison tensor. -/
structure CT (A B : Slot) extends Card A B where
  full : toCard.Full

namespace CT

instance : Preorder (CT A B) := Preorder.lift toCard

def origin (A B : Slot) : CT A B :=
  ⟨_, Card.full_origin _ _⟩

def shift (x : CT A B) (s : ℝ) : CT A B :=
  ⟨_, x.full.shift s⟩

def act (x : CT A B) (M : Matrix A' A ℚ) (hm : Card.Wide M) : CT A' B :=
  ⟨_, x.full.act hm⟩

def reix (x : CT A B) (a : A ≃ A') (b : B ≃ B') : CT A' B' :=
  ⟨_, x.full.reix a b⟩

def switch (x y : CT A B) : CT A B :=
  ⟨_, x.full.switch y.toCard⟩

def sum (x : CT A B) (y : CT A' B) : CT (A+A') B :=
  ⟨_, x.full.sum y.full⟩

def prod (x : CT A B) (y : CT A' B') : CT (A*A') (B*B') :=
  ⟨_, x.full.prod y.full⟩

def reps (x : CT A B) (D : Slot) : CT (D*A) B :=
  ⟨_, x.full.reps D⟩

end CT
end OAI.NumberTheory.BSD.C02
