module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

/-!
# Arbitrarily fine actors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

section
variable {α P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

def around (t : α → ℝ) (δ : ℝ) : α → P :=
  fun i => box (t i + δ, δ - t i)

theorem around_add (u v : α → ℝ) (a b : ℝ) :
    around (P := P) (u + v) (a + b) = around u a + around v b := by
  funext i
  simp only [around, Pi.add_apply, ← map_add]
  congr 1
  ext <;> simp <;> abel

def Inside (t : α → ℝ) (w : α → ℝ × ℝ) : Prop := ∀ i, (t i, -t i) ≤ w i

theorem Inside.add {u v : α → ℝ} {w w' : α → ℝ × ℝ}
    (hu : Inside u w) (hv : Inside v w') : Inside (u + v) (w + w') := by
  intro i
  rw [Pi.add_apply, Pi.add_apply, neg_add]
  exact add_le_add (hu i) (hv i)
end

namespace Desk

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  (D : Desk b)

def grains (w : α → ℝ × ℝ) (δ : ℝ) : Submodule K0 D.R :=
  Submodule.span K0 {r | ∃ t, Inside t w ∧ D.Shift (around t δ) r}


def Fine (w : α → ℝ × ℝ) (r : D.R) : Prop := ∀ δ : ℝ, 0 < δ → r ∈ D.grains w δ

variable {D} {w w' : α → ℝ × ℝ} {r r' : D.R}

theorem mul_grains {δ δ'} (hr : r ∈ D.grains w δ) (hr' : r' ∈ D.grains w' δ') :
    r * r' ∈ D.grains (w + w') (δ + δ') := by
  induction hr using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | mem r hr =>
    induction hr' using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | mem r' hr' =>
      obtain ⟨u, hu, h⟩ := hr
      obtain ⟨v, hv, h'⟩ := hr'
      exact Submodule.subset_span ⟨u + v, hu.add hv, by rw [around_add]; exact h.mul h'⟩

namespace Fine
theorem zero : D.Fine w 0 := fun _ _ => zero_mem _

theorem add (h : D.Fine w r) (h' : D.Fine w r') : D.Fine w (r + r') :=
  fun _ hδ => add_mem (h _ hδ) (h' _ hδ)

theorem smul (h : D.Fine w r) (c : K0) : D.Fine w (c • r) :=
  fun _ hδ => Submodule.smul_mem _ c (h _ hδ)

theorem mul (h : D.Fine w r) (h' : D.Fine w' r') : D.Fine (w + w') (r * r') := by
  intro δ hδ
  rw [← add_halves δ]
  exact mul_grains (h _ (half_pos hδ)) (h' _ (half_pos hδ))

theorem of_neutral [IsOrderedAddMonoid P] (hr : D.Shift 0 r) : D.Fine 0 r := by
  intro δ hδ
  exact Submodule.subset_span ⟨0, fun _ => by simp; exact le_rfl, hr.mono fun i =>
    by simp [around]; exact ⟨hδ.le, hδ.le⟩⟩

end Fine
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
