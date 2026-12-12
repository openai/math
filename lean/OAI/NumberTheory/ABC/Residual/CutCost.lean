module

public import OAI.NumberTheory.ABC.Residual.Formal
import OAI.NumberTheory.ABC.Witt.WeightsBasic
import Mathlib.Tactic.Ring

/-!
# Weight account after extraction

Carries weight bounds through the two operations on the formal
expansion: keeping only terms low in increment weight, and
dividing by the extracted powers.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime] [NeZero s] [Fintype ι]

/-- Bound in any auxiliary weight, for example energy. -/
theorem deg_residual {e : ι → ℕ} {f : WP (Fin 2) s R}
    {w : Var ι × Fin s → ℝ} {d : ℝ}
    (hf : Deg w d (formal p e f)) (r : ℝ) (b : ι → ℕ) :
    Deg w (d - ∑ i, b i * w (Var.base i)) (residual p r e b f) :=
  (hf.keep _).divAxes _ _

/-- Bound in a weight with specified costs at each variable.
Removes the costs for the extracted powers. Allows boosting
the cost of the increment after keeping terms through weight `r`;
for this we add `r` times the increase per unit.
-/
theorem deg_residual_scaled {e : ι → ℕ} {f : WP (Fin 2) s R}
    {g : ι → ℝ} {c c' y d : ℝ}
    (hf : Deg (scaledWt p (Var.assign g c y)) d (formal p e f))
    (hc : c ≤ c') (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r - ∑ i, b i * g i)
      (residual p r e b f) := by
  have hd : Deg (incWt p) r (kept p r e f) := onSupp_keep _ _
  have h : Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r) (kept p r e f) := by
    rw [show scaledWt p (s := s) (Var.assign g c' y) =
      scaledWt p (Var.assign g c y) + (c' - c) • incWt p by
        funext ⟨v, j⟩
        cases v <;> simp [incWt, scaledWt, Var.assign]
        ring]
    exact (hf.keep _).add_weight (hd.scaled (sub_nonneg.mpr hc))
  simpa [residual, scaledWt, Var.base, Var.assign, wt] using h.divAxes Var.base b

end OAI.NumberTheory.ABC.Residual
