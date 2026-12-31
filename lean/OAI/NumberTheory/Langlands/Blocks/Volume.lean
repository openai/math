module

public import OAI.NumberTheory.Langlands.Blocks.Blocks
public import OAI.NumberTheory.Langlands.DetNorm

/-!
# Parabolic modulus

This defines the standard character `δ_P` on the Levi, by the formula

`∏_{i<j} |det g_i|^{n_j} |det g_j|^{-n_i}`.

Its pullback to the upper block parabolic is the modular character in the Mathlib
convention, with local or adelic volume.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

open MGL

variable {R : Type} [CommRing R] [TopologicalSpace R] [UnitVol R]
variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

/-- The modulus character, expressed on the Levi. -/
def delta : (∀ i, MGL (s.size i) R) →* ℝ where
  toFun g := ∏ i, ∏ j with i < j, detNorm (g i) ^ s.size j / detNorm (g j) ^ s.size i
  map_one' := by simp
  map_mul' g h := by
    simp only [Pi.mul_apply, map_mul, mul_pow, mul_div_mul_comm, Finset.prod_mul_distrib]

variable (g : ∀ i, MGL (s.size i) R)

theorem delta_apply :
    s.delta g = ∏ i, ∏ j with i < j, detNorm (g i) ^ s.size j / detNorm (g j) ^ s.size i := rfl

theorem delta_pos : 0 < s.delta g :=
  Finset.prod_pos (fun _ _ ↦ Finset.prod_pos (fun _ _ ↦
    div_pos (pow_pos (detNorm_pos _) _) (pow_pos (detNorm_pos _) _)))

@[fun_prop]
theorem continuous_delta [IsTopologicalRing R] :
    Continuous (s.delta (R := R)) := by
  change Continuous (fun g ↦ s.delta g)
  simp only [delta_apply]
  exact continuous_finsetProd _ (fun i _ ↦ continuous_finsetProd _ (fun j _ ↦
    ((continuous_detNorm.comp (continuous_apply i)).pow _).div
      ((continuous_detNorm.comp (continuous_apply j)).pow _)
      (fun _ ↦ pow_ne_zero _ (detNorm_pos _).ne')))

theorem delta_bin {a b : ℕ} {h : a + b = n}
    (g : ∀ i, MGL ((bin a b h).size i) R) :
    (bin a b h).delta g = detNorm (g false) ^ b / detNorm (g true) ^ a := by
  simp [delta_apply, Finset.prod_filter, show ¬(true < false) by decide]

end OAI.NumberTheory.Langlands.Blocks
