module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Filter
open scoped Topology

/-- Model for an enhanced p-adic coefficient field.

Besides metric properties, it admits asymptotic maps into its algebraic-number
part, preserving even exact equations. Only the enhanced field is ultimately
used; the enhancement simplifies completeness and choice of scalars on rays.
-/
structure CPlusModel (p : Nat.Primes) where
  K : Type
  [field : NontriviallyNormedField K]
  [ultra : IsUltrametricDist K]
  [alg : NormedAlgebra ℚ_[p] K]
  [char : CharZero K]
  [complete : CompleteSpace K]
  [algClosed : IsAlgClosed K]
  norm_surj : ∀ {r : ℝ}, 0 ≤ r → ∃ x : K, ‖x‖ = r
  sphere : ∀ (x : ℕ → K) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) →
    (∀ n m, n ≤ m → dist (x n) (x m) ≤ r n) → ∃ a : K, ∀ n, dist (x n) a ≤ r n
  realize : ∃ (u : Ultrafilter ℕ) (ρ : ℕ → K → K),
    (∀ x, IsAlgebraic ℚ x → ∀ n, ρ n x = x) ∧
    (∀ n x, IsAlgebraic ℚ (ρ n x)) ∧
    (∀ x y, ∀ᶠ n in u, ρ n (x + y) = ρ n x + ρ n y) ∧
    (∀ x y, ∀ᶠ n in u, ρ n (x * y) = ρ n x * ρ n y) ∧
    (∀ x, Tendsto (fun n => ‖ρ n x‖) u (𝓝 ‖x‖))

attribute [instance] CPlusModel.field CPlusModel.ultra CPlusModel.alg CPlusModel.char
  CPlusModel.complete CPlusModel.algClosed

lemma norm_eq_of_algHom {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedField E] [NormedField F]
    [NormedAlgebra 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAlgebra 𝕜 F]
    (f : E →ₐ[𝕜] F) (x : E) : ‖f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have le_aux (y : E) (hy : y ≠ 0) : ‖f y‖ ≤ ‖y‖ := by
    by_contra! lt
    have hpos := norm_pos_iff.mpr hy
    let L := LinearMap.toContinuousLinearMap f.toLinearMap
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖L‖ ((one_lt_div hpos).mpr lt)
    rw [div_pow, lt_div_iff₀ (pow_pos hpos _), ←norm_pow, ←norm_pow, ←map_pow] at hn
    exact hn.not_ge (L.le_opNorm _)
  apply le_antisymm (le_aux x hx)
  have h := le_aux _ (inv_ne_zero hx)
  rwa [map_inv₀, norm_inv, norm_inv, inv_le_inv₀
    (norm_pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr hx)) (norm_pos_iff.mpr hx)] at h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
