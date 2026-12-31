module

public import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-! # Matrices of set maps on marks -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Matrix

variable {d e f : Type}

open scoped Classical in
/-- Matrix of a set map on marks. Supplied with Gaussian rational entries. -/
def markMatrix (s : d → e) : Matrix d e GaussRat :=
  of (fun i j => if s i = j then 1 else 0)

theorem markMatrix_apply [DecidableEq e] (s : d → e) (i : d) (j : e) :
    markMatrix s i j = if s i = j then 1 else 0 := by
  by_cases h : s i = j <;> simp [markMatrix,h]

theorem markMatrix_mul [Fintype e] (s : d → e) (t : e → f) :
    markMatrix s * markMatrix t = markMatrix (t ∘ s) := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp_rw [markMatrix_apply, ite_mul, zero_mul, one_mul]
  simp

theorem markMatrix_id [DecidableEq d] : markMatrix (id : d → d) = 1 := by
  apply Matrix.ext
  simp [markMatrix_apply, one_apply]

theorem markMatrix_sum {d' e' : Type} (s : d → d') (t : e → e') :
    markMatrix (Sum.map s t) = fromBlocks (markMatrix s) 0 0 (markMatrix t) := by
  classical
  apply Matrix.ext
  rintro (_|_) (_|_) <;> simp [markMatrix_apply]

theorem markMatrix_inl [DecidableEq d] :
    markMatrix (@Sum.inl d e) = fromCols 1 0 := by
  classical
  apply Matrix.ext
  rintro _ (_|_) <;> simp [markMatrix_apply,one_apply]

theorem markMatrix_inr [DecidableEq e] :
    markMatrix (@Sum.inr d e) = fromCols 0 1 := by
  classical
  apply Matrix.ext
  rintro _ (_|_) <;> simp [markMatrix_apply,one_apply]

variable [Fintype d] [Fintype e]

theorem sum_eq_pull (W : Width d) (V : Width e) :
    W.sum V = W.pull (markMatrix Sum.inl) + V.pull (markMatrix Sum.inr) := by
  classical
  rw [markMatrix_inl, markMatrix_inr, Width.pull_fst, Width.pull_snd]
  exact W.sum_eq_add V

theorem sum_swap (W : Width d) (V : Width e) :
    (W.sum V).pull (markMatrix Sum.swap) = V.sum W := by
  simp only [sum_eq_pull, Width.add_pull, ← Width.pull_mul, markMatrix_mul]
  exact add_comm _ _

variable [Fintype f]

theorem sum_assoc (W : Width d) (V : Width e) (U : Width f) :
    ((W.sum V).sum U).pull (markMatrix (Equiv.sumAssoc d e f)) = W.sum (V.sum U) := by
  simp only [sum_eq_pull, Width.add_pull, ← Width.pull_mul, markMatrix_mul]
  exact add_assoc _ _ _

namespace Division

variable [Division] [Laws] {W W' : Width d} {V V' : Width e} {U U' : Width f}

theorem box_symbol (x : Arrow W W') (y : Arrow V V') :
    symbol (box x y) =
      changeVars (markMatrix Sum.inl) (symbol x) *
      changeVars (markMatrix Sum.inr) (symbol y) := by
  classical
  rw [Laws.symbol_box, markMatrix_inl, markMatrix_inr]

open Laws

theorem box_swap (x : Arrow W W') (y : Arrow V V') :
    symbol (pull (markMatrix Sum.swap) (box x y)) = symbol (box y x) := by
  simp only [symbol_pull, box_symbol, changeVars_mul, changeVars_changeVars, markMatrix_mul]
  exact mul_comm _ _

theorem box_assoc (x : Arrow W W') (y : Arrow V V') (z : Arrow U U') :
    symbol (pull (markMatrix (Equiv.sumAssoc d e f)) (box (box x y) z)) =
      symbol (box x (box y z)) := by
  simp only [symbol_pull, box_symbol, changeVars_mul, changeVars_changeVars, markMatrix_mul]
  exact mul_assoc _ _ _

theorem box_pull {d' e' : Type} [Fintype d'] [Fintype e']
    (L : Matrix d d' GaussRat) (M : Matrix e e' GaussRat)
    (x : Arrow W W') (y : Arrow V V') :
    symbol (pull (fromBlocks L 0 0 M) (box x y)) = symbol (box (pull L x) (pull M y)) := by
  classical
  simp only [symbol_pull, symbol_box, changeVars_mul, changeVars_changeVars,
    fromCols_mul_fromBlocks, mul_fromCols]
  simp

end Division
end OAI.NumberTheory.Langlands.ED
