module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Ceiling

/-!
# Kernel rank via stacked kernels.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Combinatorics.Langlands

open Filter Submodule
open scoped ENNReal

variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
variable {p : ℕ} {v : R → ℝ≥0∞}

variable [Module R N]

lemma gap_range (v : R → ℝ≥0∞) (f : M →ₗ[R] N) :
    valGap v f.range ⊥ = valGap v ⊤ f.ker := by
  rw [LinearMap.range_eq_map, gapMap]
  rfl

lemma gap_ker_lt_top (f : M →ₗ[R] N)
    (h : valGap v f.range ⊥ < ∞) (X : Submodule R M) :
    valGap v X f.ker < ∞ := by
  rw [gap_range] at h
  exact (valGap_mono le_top le_rfl).trans_lt h

variable {P : Type} [AddCommGroup P] [Module R P]

lemma Grav.ker (h : Grav p v)
    {f : M →ₗ[R] N} {X : Submodule R M} {g : M →ₗ[R] P}
    (e : g.ker = f.ker ⊓ X) (hf : valGap v f.range ⊥ < ∞) :
    valGap v f.ker X = valGap v g.range ⊥ - valGap v f.range ⊥ := by
  have add : valGap v g.range ⊥ = valGap v f.range ⊥ + valGap v f.ker X := by
    rw [gap_range, gap_range, e, ← Grav.inf v f.ker X, h.add inf_le_left le_top]
  rw [add, ENNReal.add_sub_cancel_left hf.ne]
