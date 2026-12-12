module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.Rank

/-!
# A coefficient detects dual growth

For large `d`, take `L = 2d + 1` and consider linear forms whose
values on a fixed basis have degree at most `L`. Such a form has
growth at most `d` if its coefficient of degree `L` vanishes on
the degree-`d` part of the filtration.
-/

public section
namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}
variable [IsScalarTower k k[X] A]

-- Shift up to the test coefficient.
private lemma improve (h : DegreeFiltration V N g) {d s : ℕ} {f : Dual k[X] A}
    (hz : ∀ x ∈ V d, (f x).coeff (2 * d + 1) = 0)
    {x : A} (hx : x ∈ V s) (hx' : (f x).natDegree ≤ 2 * d + 1) :
    (f x).natDegree ≤ s + d := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hx'
  have hle : n + s ≤ d := by omega
  have H := hz _ (h.mono hle (h.of_smul (natDegree_X_pow_le n) hx))
  rw [map_smul, smul_eq_mul, hn, coeff_X_pow_mul] at H
  rw [leadingCoeff_eq_zero.mp H, natDegree_zero] at hlt
  omega

lemma DegreeFiltration.exists_block (h : DegreeFiltration V N g)
    {I : Type*} [Fintype I] (b : Basis I k[X] A) :
    ∀ᶠ d in atTop, ∃ F : Submodule k (Dual k[X] A),
      Module.Finite k F ∧
      finrank k F = N * (2 * d + 2) ∧
      ∀ f ∈ F, (∀ x ∈ V d, (f x).coeff (2 * d + 1) = 0) → Growth V f d := by
  obtain ⟨s, hs, hb, hc⟩ := (h.growth_test.and (h.bounded b)).exists
  let e : Dual k[X] A ≃ₗ[k] (I → k[X]) := (b.constr k).symm
  filter_upwards [eventually_ge_atTop (3 * s)] with d hd
  refine ⟨block e (2 * d + 1), inferInstance, ?_, fun f hf hz ↦ ?_⟩
  · rw [finrank_block, h.card_basis b]
  -- Improve first on basis elements...
  have hfb (i) : (f (b i)).natDegree ≤ s + d :=
    improve h hz (hb i) ((mem_block e).mp hf i)
  -- ...then on the whole s-th step. Here the improved bound on basis
  -- elements implies degree ≤ (s + s) + (s + d) ≤ L.
  refine hs f d fun x hx ↦ improve h hz hx ?_
  rw [← b.sum_repr x, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  exact (natDegree_mul_le_of_le (hc i s x hx) (hfb i)).trans (by omega)

end OAI.NumberTheory.ABC.Curve.Hurwitz
