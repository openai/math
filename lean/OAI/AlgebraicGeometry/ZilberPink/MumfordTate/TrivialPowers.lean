module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Tensor

/-!
# Multiple copies of the trivial expression

Essentially PeriodRelations' `Reconstruction.Line.Pack.rows .one` (we take
the left-recursive convention). To take copies of an arbitrary tensor
expression we will tensor with this one.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open Matrix OAI.NumberTheory.Transcendence.Groups

def unitsExpr : ℕ → TensorExpr
  | 0 => .one
  | n+1 => (unitsExpr n).plus .one

theorem stock_unitsExpr (n : ℕ) : stock (unitsExpr n) = 2*n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unitsExpr, stock, ih, stock]
    omega

theorem cost_unitsExpr (n : ℕ) : cost (unitsExpr n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unitsExpr, cost, ih]
    rfl

variable {m : Type} [DecidableEq m] [Fintype m] {R : Type*}

variable (m) in
theorem card_idx_unitsExpr (n : ℕ) : Fintype.card ((unitsExpr n).idx m) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card ((unitsExpr n).idx m ⊕ Unit) = _
    rw [Fintype.card_sum, ih]
    rfl

theorem eval_unitsExpr [CommRing R] (n : ℕ) (g : GL m R) :
    (unitsExpr n).eval g = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unitsExpr, TensorExpr.eval_plus, ih, TensorExpr.eval_one]
    exact map_one _

theorem wt_unitsExpr (n : ℕ) (d : m → ℤ) : wt (unitsExpr n) d = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Sum.elim (wt (unitsExpr n) d) (fun _ : Unit => 0) = 0
    rw [ih]
    funext i
    cases i <;> rfl

theorem pulse_unitsExpr [AddCommGroup R] (n : ℕ) (a : Matrix m m R) :
    lieAction (unitsExpr n) a = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fromBlocks (lieAction (unitsExpr n) a) 0 0 (0 : Matrix Unit Unit R) = 0
    rw [ih, fromBlocks_zero]

end OAI.AlgebraicGeometry.ZilberPink.Period
