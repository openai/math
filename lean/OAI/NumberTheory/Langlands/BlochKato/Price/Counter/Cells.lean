module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Free-module elementary cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {ι O : Type} [CommRing O]

/-- A basis cell. -/
def cell (i : ι) : ι →₀ O := Finsupp.single i 1

lemma cell_apply (i j : ι) :
    (cell i : ι →₀ O) j = if i = j then 1 else 0 := Finsupp.single_apply

lemma cell_self (i : ι) : (cell i : ι →₀ O) i = 1 := Finsupp.single_eq_same

lemma smul_cell (r : O) (i : ι) : r • cell i = Finsupp.single i r := by
  simp [cell]

lemma cells_induction {motive : (ι →₀ O) → Prop} (x : ι →₀ O)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (r : O) x, motive x → motive (r • x))
    (basis : ∀ i, motive (cell i)) :
    motive x :=
  Finsupp.induction_linear x zero add fun i r => smul_cell r i ▸ smul r _ (basis i)

lemma cells_sum (x : ι →₀ O) :
    ∑ i ∈ x.support, x i • cell i = x := by
  simp only [smul_cell]
  exact Finsupp.sum_single x

variable {V : Type} [AddCommMonoid V] [Module O V]

@[simp]
lemma on_cell (v : ι → V) (i : ι) :
    Finsupp.linearCombination O v (cell i) = v i := by
  simp [cell]

lemma cells_ext {f g : (ι →₀ O) →ₗ[O] V}
    (h : ∀ i, f (cell i) = g (cell i)) : f = g := by
  apply LinearMap.ext
  intro x
  rw [← cells_sum x, map_sum, map_sum]
  simp [h]

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
