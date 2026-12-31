module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section
open scoped Ac


open Var Matrix

variable {α : Type} [Fintype α]

/-- Evaluate on a scalar probe (embedded as blocks scalar times identity),
adding a central diagonal shift. -/
def bill (M : ModeAlg) (q : α → ℝ) (g : M.Sq α) (r : ℝ) (v : α → ℝ) : ℝ :=
  M.eval g (M.square (λ i => v i • 1)) + (∑ i, q i * (v i)^2)*r

variable (M : ModeAlg) (q : α → ℝ) (g : M.Sq α) (r : ℝ)

theorem theta_one : M.theta 1 = 1 := by
  change MatrixVolume.theta (1 : MatrixVolume.Mat M.n) = _
  simp [MatrixVolume.theta, ne_of_gt M.n_pos]

theorem theta_eval (h : M.Sq α) :
    M.eval g h = ∑ i, ∑ j, M.theta (g i j * h j i) := by
  change M.theta ((g * h).trace) = _
  simp [trace, Matrix.mul_apply]

theorem bill_eq (v : α → ℝ) :
    bill M q g r v =
      (∑ i, ∑ j, v i * v j * M.theta (g i j)) + (∑ i, q i * (v i)^2)*r := by
  unfold bill
  rw [theta_eval]
  simp [ModeAlg.square, ModeAlg.dyad, star_smul,
    smul_eq_mul, mul_assoc]

theorem bill_single [DecidableEq α] (i : α) (x : ℝ) :
    bill M q g r (Pi.single i x) = x*x*M.theta (g i i) + q i * x^2*r := by
  rw [bill_eq]
  simp [Pi.single_apply, sq, ite_mul, mul_ite]

/-- Slots used by a placement. First the A probes; then left and right B. -/
abbrev Ports (w : Ctx Noise) (J : Type) := w.pos ⊕ (J ⊕ J)

variable {β : Type} [Fintype β]

theorem bill_fromBlocks (h : M.Sq β) (v q : α ⊕ β → ℝ) :
    bill M q (fromBlocks g 0 0 h) r v =
      bill M (q ∘ .inl) g r (v ∘ .inl) + bill M (q ∘ .inr) h r (v ∘ .inr) := by
  simp [bill_eq, Fintype.sum_sum_type, Function.comp]
  ring

theorem bill_submatrix (e : α ≃ β) (q v : β → ℝ) :
    bill M q (g.submatrix e.symm e.symm) r v = bill M (q ∘ e) g r (v ∘ e) := by
  simp [bill_eq, ← Equiv.sum_comp e, Function.comp]

end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
