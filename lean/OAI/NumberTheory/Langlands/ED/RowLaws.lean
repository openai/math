module

public import OAI.NumberTheory.Langlands.ED.Row
public import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic

/-! # Compatibility of row pencils with pullbacks -/

public section

namespace OAI.NumberTheory.Langlands.ED

open scoped Matrix

variable {d e : Type} [Fintype d]

lemma row_mul (x : d → GaussRat) (M : Matrix d e GaussRat) :
    row x * M = row (x ᵥ* M) := rfl

lemma twice_pull (x : d → GaussRat) (M : Matrix d e GaussRat) :
    (twice x).pull M = twice (x ᵥ* M) := by
  simp [twice]

namespace Division
open Laws

variable [Fintype e] [Division] [Laws]
variable (W : Width d) (x : d → GaussRat)

lemma symbol_sqArrow (f) : symbol (sqArrow W x f) = changeVars (row x) (symbol f) := by
  rw [sqArrow, symbol_castArrow, symbol_tensor, symbol_id, symbol_pull, mul_one]

lemma pull_sqArrow (M : Matrix d e GaussRat) (f) :
    pull M (sqArrow W x f) =
      castArrow rfl (by rw [Width.add_pull, twice_pull]) (sqArrow (W.pull M) (x ᵥ* M) f) := by
  apply symbol_injective
  rw [symbol_pull, symbol_sqArrow, symbol_castArrow, symbol_sqArrow,
    changeVars_changeVars, row_mul]

lemma symbol_sqS : symbol (sqS W x) = changeVars (row x) (symbol (s 0 ())) :=
  symbol_sqArrow W x _

lemma pull_sqS (M : Matrix d e GaussRat) :
    pull M (sqS W x) =
      castArrow rfl (by rw [Width.add_pull, twice_pull]) (sqS (W.pull M) (x ᵥ* M)) :=
  pull_sqArrow W x M _

lemma sqS_single [DecidableEq d] (i : d) :
    sqS W (Pi.single i 1) = castArrow rfl (by rw [twice_single]) (s W i) := by
  apply symbol_injective
  rw [symbol_sqS, symbol_castArrow]
  exact (symbol_s W i).symm

lemma symbol_sqT : symbol (sqT W x) = changeVars (row x) (symbol (t 0 ())) :=
  symbol_sqArrow W x _

lemma pull_sqT (M : Matrix d e GaussRat) :
    pull M (sqT W x) =
      castArrow rfl (by rw [Width.add_pull, twice_pull]) (sqT (W.pull M) (x ᵥ* M)) :=
  pull_sqArrow W x M _

lemma sqT_single [DecidableEq d] (i : d) :
    sqT W (Pi.single i 1) = castArrow rfl (by rw [twice_single]) (t W i) := by
  apply symbol_injective
  rw [symbol_sqT, symbol_castArrow]
  exact (symbol_t W i).symm

end Division
end OAI.NumberTheory.Langlands.ED
