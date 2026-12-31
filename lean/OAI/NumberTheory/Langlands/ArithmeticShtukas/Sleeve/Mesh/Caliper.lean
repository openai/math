module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom

/-!
# Lengths of attachment panels

Use panels of these lengths (slightly longer than the incoming allowable
thickness bound). The ratio of any two such choices, even across
different widths, eventually stabilizes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Mesh

open Filter Topology

def Thin (μ : Mesh) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ j in μ.along, (μ.d j : ℝ) < ε

def fine (w : Depth) : Mesh := ⟨w, atTop, inferInstance⟩

lemma fine_thin (w : Depth) : (fine w).Thin := by
  intro ε e
  obtain ⟨n, h⟩ := exists_nat_gt ((w : ℝ) / ε)
  change ∀ᶠ j : ℕ in atTop, (w : ℝ) / (j + 1 : ℝ) < ε
  filter_upwards [eventually_ge_atTop n] with j hj
  rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' e]
  exact h.trans (lt_add_of_le_of_pos (by exact_mod_cast hj) one_pos)

def caliper (μ : Mesh) (w : Depth) (k j : ℕ) : Depth :=
  ⟨min w.1 (((k:ℝ) + 1) * (μ.d j : ℝ)), lt_min w.2 (mul_pos (by positivity) (μ.d j).2)⟩

lemma stop (μ : Mesh) (w : Depth) (k j : ℕ) :
    (μ.caliper w k j : ℝ) ≤ w := min_le_left ..

lemma short (μ : Mesh) (w : Depth) (k j : ℕ) :
    (μ.caliper w k j : ℝ) ≤ ((k:ℝ) + 1) * (μ.d j : ℝ) := min_le_right ..

variable {μ : Mesh}

lemma Thin.eventually (h : μ.Thin) (w : Depth) (k : ℕ) (δ : ℝ) (e : 0 < δ) :
    ∀ᶠ j in μ.along, (μ.caliper w k j : ℝ) < δ ∧
      (μ.caliper w k j : ℝ) = ((k:ℝ) + 1) * (μ.d j : ℝ) := by
  have kp : 0 < (k:ℝ) + 1 := by positivity
  filter_upwards [h _ (div_pos (lt_min e w.2) kp)] with j hj
  obtain ⟨a,b⟩ := lt_min_iff.mp ((lt_div_iff₀' kp).mp hj)
  exact ⟨(μ.short ..).trans_lt a, min_eq_right b.le⟩
