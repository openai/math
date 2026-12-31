module

public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.LimitAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.DuoTrace

/-!
# Two-step limit into a local arithmetic LMS

Given Step systems on D. Widen rows to sequences of constant dimension.
At every step, take system limit on widened rows; then take the local
step blow-up, which embeds into a measured system.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen

open _root_.Filter LMS

variable [CompletionTheory.{0}] {D : Ac.{0}} [Tensor D] [Rows D]
  {R : Arith}

structure Horizon (S : Step → LMS D) (v : R.Place) where
  C : Ac.{0}
  [tensor : Tensor C]
  [rows : Rows C]
  [rat : QLinear C]
  e : ℕ → RowFun C D
  lift (A : ℕ → Row D) (hc : ∀ i, (A i).dim = (A 0).dim) :
    ∃ B : Row C, ∀ n, (e n).row B = A n
  T : Step → LMS C
  u : Ultrafilter ℕ
  large : u.toFilter ≤ atTop
  lim (j) : Limit u (fun n => (S j).pull (e n)) (T j)
  duo : Duo T
  f : RowFun C R.B
  neutral (A) : Arith.Bundle.Neutral (R := R) (f A)
  loc : Embedding duo.loc.sys (v.system.pull f)

attribute [instance] Horizon.tensor Horizon.rows Horizon.rat

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen
