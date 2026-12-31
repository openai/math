module

public import OAI.Analysis.Langlands.PSquare.SquareHilbert
public import OAI.Analysis.Langlands.PSquare.SquareSequence
public import OAI.Analysis.Langlands.Square.Contract
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Product and contraction in projective square -/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Langlands.PSquare

open scoped TensorProduct

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Contract coefficients over the completed symmetric product. -/
def contract : H ⊗[ℝ] V →ₗ[ℝ] H ⊗[ℝ] V →ₗ[ℝ] PSquare ℝ H :=
  LinearMap.compr₂ Square.contract algebraic

theorem contract_eq (x y : H ⊗[ℝ] V) :
    contract x y = algebraic (Square.contract x y) := rfl

@[simp] theorem contract_tmul (a b : H) (v w : V) :
    contract (a ⊗ₜ v) (b ⊗ₜ w) = inner ℝ v w • mul ℝ a b := by
  simp [contract_eq, algebraic]

theorem map_contract (f : H →L[ℝ] H') (g : V →ₗ[ℝ] W)
    (hg : ∀ v w, inner ℝ (g v) (g w) = inner ℝ v w) (x y) :
    map f (contract x y) =
      contract (TensorProduct.map f.toLinearMap g x) (TensorProduct.map f.toLinearMap g y) := by
  rw [contract_eq, contract_eq, map_algebraic, Square.map_contract _ g hg]

theorem trace_contract (x y : H ⊗[ℝ] V) :
    trace (contract x y) = inner ℝ x y := by
  induction x with
  | add => simp [*, inner_add_left]
  | tmul =>
    induction y <;> simp [*, inner_add_right, TensorProduct.inner_tmul, _root_.mul_comm]

end OAI.Analysis.Langlands.PSquare
