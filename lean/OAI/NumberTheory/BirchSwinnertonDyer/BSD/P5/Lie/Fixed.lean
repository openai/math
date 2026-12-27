module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Clear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.ArchCost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter
open scoped ENNReal


variable {R : Type*} {a b : Type}

/-- One-entry matrix. -/
def cell (x : R) : Matrix Unit Unit R := Matrix.of fun _ _ ↦ x

@[simp] theorem cell_apply (x : R) (i j : Unit) : cell x i j = x := rfl

@[simp] theorem cell_zero [Zero R] : cell (0 : R) = 0 := rfl

@[simp] theorem cell_one [Zero R] [One R] : cell (1 : R) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp

@[simp] theorem cell_add [Add R] (x y : R) : cell (x + y) = cell x + cell y := rfl
@[simp] theorem cell_neg [Neg R] (x : R) : cell (-x) = -cell x := rfl
@[simp] theorem cell_sub [Sub R] (x y : R) : cell (x - y) = cell x - cell y := rfl

@[simp] theorem cell_smul {S : Type*} [SMul S R] (s : S) (x : R) :
    cell (s • x) = s • cell x := rfl

@[simp] theorem cell_mul [AddCommMonoid R] [Mul R] (x y : R) : cell (x * y) = cell x * cell y := by
  ext i j
  simp [Matrix.mul_apply]

theorem single_via_cell [DecidableEq a] [DecidableEq b] [Semiring R] (i : a) (j : b) (x : R) :
    Matrix.single i j x = Matrix.single i () (1 : R) * cell x * Matrix.single () j (1 : R) := by
  rw [Matrix.single_mul_mul_single, cell_apply, one_mul, mul_one]

theorem cell_get [DecidableEq a] [DecidableEq b] [Fintype a] [Fintype b] [Semiring R]
    (X : Matrix a b R) (i : a) (j : b) :
    cell (X i j) = Matrix.single () i (1 : R) * X * Matrix.single j () (1 : R) := by
  rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  ext ⟨⟩ ⟨⟩
  simp

variable {I : Type*}

theorem Clear.cells [Finite a] [Finite b] [Ring R] {s : Subring R}
    {X : I → Matrix a b R} :
    Clear s X ↔ ∀ i j, Clear s (fun k ↦ cell (X k i j)) := by
  constructor
  · rintro ⟨d, hd, h⟩ i j
    exact ⟨d, hd, fun k _ _ ↦ h k i j⟩
  · intro h
    obtain ⟨d,hd,h⟩ := common_pred
      (fun ij : a × b => fun d => ∀ k, Entries (s : Set R) (d • cell (X k ij.1 ij.2)))
      (fun ij ↦ h ij.1 ij.2)
      (fun _ _ _ hde h k ↦ (h k).of_dvd hde)
    exact ⟨d, hd, fun k i j ↦ h (i,j) k () ()⟩

namespace Ops

variable {p : Nat.Primes} {O : Ops p}
variable [Finite a] [Finite b] {n : I → ℕ}


theorem Cong.cells {X : I → Matrix a b O.F} :
    O.Cong n X ↔ ∀ i j, O.Cong n (fun k ↦ cell (X k i j)) :=
  Clear.cells

variable [Laws O] {X : I → Matrix a b O.R}

theorem Cheap.single_one [DecidableEq a] [DecidableEq b] (i : a) (j : b) :
    O.Cheap n (fun _ ↦ Matrix.single i j (1 : O.R)) := by
  refine .wiring fun _ k ↦ ?_
  by_cases h : i = k
  · right
    refine ⟨j, fun l ↦ ?_⟩
    simp [Matrix.single, h, eq_comm]
  · left
    intro l
    simp [Matrix.single, h]

theorem Cheap.cells :
    O.Cheap n X ↔ ∀ i j, O.Cheap n (fun k ↦ cell (X k i j)) := by
  classical
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  constructor
  · intro h i j
    simp_rw [cell_get]
    exact ((single_one _ _).mul h).mul (single_one _ _)
  · intro h
    rw [show X = fun k ↦ ∑ i, ∑ j, Matrix.single i j (X k i j)
      from funext (fun _ ↦ Matrix.matrix_eq_sum_single _)]
    refine sum fun i _ ↦ sum fun j _ ↦ ?_
    simp_rw [single_via_cell i j]
    exact ((single_one _ _).mul (h i j)).mul (single_one _ _)


theorem Tiny.cells :
    O.Tiny n X ↔ ∀ i j, O.Tiny n (fun k ↦ cell (X k i j)) := by
  classical
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  constructor
  · intro h i j
    simp_rw [cell_get]
    exact ((Cheap.single_one _ _).mul_tiny h).mul_cheap (Cheap.single_one _ _)
  · intro h
    rw [show X = fun k ↦ ∑ i, ∑ j, Matrix.single i j (X k i j)
      from funext (fun _ ↦ Matrix.matrix_eq_sum_single _)]
    refine sum fun i _ ↦ sum fun j _ ↦ ?_
    simp_rw [single_via_cell i j]
    exact ((Cheap.single_one _ _).mul_tiny (h i j)).mul_cheap (Cheap.single_one _ _)

end Ops

namespace Ops

variable {p : Nat.Primes}

/-- Additional pointwise properties of the coefficient rings, for the
tame fixed-denominator settings of the Lie argument. -/
class Background (O : Ops p) : Prop extends O.Laws where
  arith (x : O.A) : ∃ d : ℕ, 0 < d ∧ (d • x) ∈ O.ai
  tower (x : O.F) : ∃ d : ℕ, 0 < d ∧ (d • x) ∈ O.fi
  cheap (x : O.A) : O.Cheap (id : ℕ → ℕ) (fun _ ↦ cell (O.ar x))


variable {O : Ops p} [O.Background] [Finite a] [Finite b]

theorem AClear.const (X : Matrix a b O.A) :
    O.AClear (fun _ : I ↦ X) := by
  refine Clear.cells.mpr fun i j ↦ ?_
  obtain ⟨d,hd,h⟩ := Background.arith (X i j)
  exact ⟨d,hd,fun _ _ _ ↦ h⟩

theorem PClear.const (X : Matrix a b O.F) :
    O.PClear (fun _ : I ↦ X) := by
  refine Clear.cells.mpr fun i j ↦ ?_
  obtain ⟨d,hd,h⟩ := Background.tower (X i j)
  exact ⟨d,hd,fun _ _ _ ↦ h⟩

theorem Cheap.arith (n : I → ℕ) (X : Matrix a b O.A) :
    O.Cheap n (fun _ ↦ O.Rm X) :=
  Cheap.cells.mpr fun i j ↦ (Background.cheap (X i j)).reindex n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
