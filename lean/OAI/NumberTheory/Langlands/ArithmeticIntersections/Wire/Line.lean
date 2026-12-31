module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Tape
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
import OAI.NumberTheory.Langlands.Tensor.Calc

/-!
# Diagonal tapes and products
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

variable {K X α ι : Type} [Field K]

namespace Tape

lemma sum_valid {A : Format X α} {f : ι → α → ℝ}
    (hf : ∀ i, A.LocalSum (f i)) (s : Finset ι) :
    A.LocalSum (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp; exact .const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact .add (hf _) ih

@[simps]
def pi [Fintype ι] {β : ι → Type} (T : ∀ i, Tape X (β i)) : Tape X (∀ i, β i) where
  fmt := .pi (fun i => (T i).fmt)
  score a := ∑ i, (T i).score (a i)
  valid := sum_valid (A := .pi (fun i => (T i).fmt)) (f := fun i a => (T i).score (a i))
    (fun i => (T i).valid.comp _ (fun x => ⟨x, fun _ _ h => h i⟩)) _

/-- Diagonal between two sites. -/
def line (x y : X) (σ : α → ℝ) : Tape X α where
  fmt := .diag {x,y} (by simp)
  score := σ
  valid := .diag ..

@[simp]
lemma line_score (x y : X) (σ : α → ℝ) : (line x y σ).score = σ := rfl

@[simp]
lemma line_eqAt (x y : X) (σ : α → ℝ) (z i j) :
    (line x y σ).fmt.eqAt z i j ↔ (z=x ∨ z=y → i=j) := by
  simp [line]

abbrev thread (x y : X) (α : Type) : Tape X α := line x y (fun _ => 0)

end Tape

namespace Fare

variable (p : Fare K)

lemma cost_pi [Fintype ι] {β : ι → Type} [∀ i, Finite (β i)] [∀ i, Nonempty (β i)]
    (T : ∀ i, Tape ℂ (β i)) :
    p.cost (.pi T) = ∑ i, p.cost (T i) := by
  apply WithBot.coe_eq_coe.mp
  simp only [WithBot.coe_sum, coe_cost]
  simpa only [Tape.pi, finsum_eq_sum_of_fintype, finprod_one] using
    p.sc.pi _ (fun _ _ => 1) _ (fun i => (T i).valid)

lemma cost_line [Finite α] [Nonempty α] (x y : ℂ) (σ : α → ℝ) :
    (p.cost (.line x y σ) : WithBot ℝ) =
      soft (dist x y) (fun i => ↑(σ i)) := by
  rw [coe_cost]
  simp only [Tape.line, p.sc.diag, Tariff.side_trivial, Tariff.charge_one, add_zero, zero_add]
  rw [← p.law.gap_eq]
  rfl

lemma cost_thread (x y : ℂ) (α : Type) [Finite α] [Nonempty α] :
    p.cost (.thread x y α) = dist x y * Real.log (Nat.card α) := by
  rw [← WithBot.coe_eq_coe, Tape.thread, cost_line, soft_const dist_nonneg]
  simp

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
