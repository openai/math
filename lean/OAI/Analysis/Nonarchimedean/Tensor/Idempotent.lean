module

public import OAI.Analysis.Nonarchimedean.Tensor.Isometry
public import OAI.Analysis.Nonarchimedean.Tensor.Rank
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Idempotents in the completed tensor product

Over a complete ultrametric field of characteristic p, passing to the completed
tensor product of two Banach algebras does not create new idempotents.
The key point is that iterating Frobenius does not increase tensor rank.

We deduce: if the base is separably closed in the left algebra, idempotents come
from the right algebra. Thus if the latter is connected, so is the completed
tensor product.
-/

public section
noncomputable section
open scoped TensorProduct
open Polynomial Module Filter Topology

namespace OAI.Analysis.Nonarchimedean.Tensor

section Algebraic

variable {K S T : Type*} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  (p : ℕ) [CharP K p]

private theorem separable_of_tail {x : S}
    (h : x ∈ Submodule.span K (Set.range fun n : ℕ => x ^ (p ^ (n+1)))) :
    IsSeparable K x := by
  let V := (LinearMap.ker (derivative (R := K))).map (aeval x).toLinearMap
  suffices x ∈ V by
    obtain ⟨f, hf, he⟩ := this
    change derivative f = 0 at hf
    change aeval x f = x at he
    have hs : (X - f).Separable := ⟨0, 1, by simp [hf]⟩
    exact hs.of_dvd (minpoly.dvd _ _ (by simp [he]))
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨n, rfl⟩
  refine ⟨X ^ (p ^ (n+1)), ?_, ?_⟩
  · change derivative (R := K) _ = 0
    rw [derivative_X_pow]
    simp
  · change aeval x _ = _
    simp

private theorem eventually_separable (V : Submodule K S) [Module.Finite K V]
    (x : S) (hx : ∀ n : ℕ, x ^ (p ^ n) ∈ V) :
    ∀ᶠ n : ℕ in atTop, IsSeparable K (x ^ (p ^ n)) := by
  let u (n : ℕ) := x ^ (p ^ n)
  let W (n : ℕ) := Submodule.span K (u '' Set.Ici n)
  have hWV (n) : W n ≤ V := Submodule.span_le.mpr (by rintro _ ⟨m, -, rfl⟩; exact hx m)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := wellFounded_lt.has_min (Set.range fun n => finrank K (W n))
    (Set.range_nonempty _)
  filter_upwards [eventually_ge_atTop m] with n hn
  have := Submodule.finiteDimensional_of_le (hWV m)
  have he : W (n+1) = W m :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (by omega))))
      (le_of_not_gt (hm _ ⟨_, rfl⟩))
  have hun : u n ∈ W (n+1) := he.symm ▸ Submodule.subset_span ⟨n, hn, rfl⟩
  apply separable_of_tail p
  refine Submodule.span_mono ?_ hun
  rintro _ ⟨k, hk : n+1 ≤ k, rfl⟩
  refine ⟨k-n-1, ?_⟩
  dsimp only [u]
  rw [← pow_mul, ← pow_add, show n + (k-n-1 + 1) = k by omega]

variable [Fact (Nat.Prime p)]

private theorem decomp_frob {ι : Type*} [Fintype ι] {z : S ⊗[K] T} {x : ι → S} {y : ι → T}
    (he : z = ∑ i, x i ⊗ₜ[K] y i) (n : ℕ) :
    z ^ (p ^ n) = ∑ i, (x i ^ (p ^ n)) ⊗ₜ[K] (y i ^ (p ^ n)) := by
  cases subsingleton_or_nontrivial (S ⊗[K] T)
  · exact Subsingleton.elim ..
  have := charP_of_injective_algebraMap (algebraMap K (S ⊗[K] T)).injective p
  rw [he, sum_pow_char_pow]
  simp only [Algebra.TensorProduct.tmul_pow]

theorem rank_frobenius_le (z : S ⊗[K] T) (n : ℕ) : rank (z ^ (p ^ n)) ≤ rank z := by
  obtain ⟨x, y, he⟩ := exists_sum_tmul_rank z
  rw [decomp_frob p he n]
  simpa only [Fintype.card_fin] using
    rank_le_card K (fun i => x i ^ (p ^ n)) (fun i => y i ^ (p ^ n))

include p

/-- Idempotents in the algebraic tensor product have a decomposition with
separable left coefficients. Indeed every Frobenius twist of an optimal
decomposition is again optimal; so the Frobenius orbits of the left coefficients
lie in a fixed finite-dimensional space. -/
theorem exists_separable_decomposition (z : S ⊗[K] T) (hz : IsIdempotentElem z) :
    ∃ (x : Fin (rank z) → S) (y : Fin (rank z) → T),
      z = ∑ i, x i ⊗ₜ[K] y i ∧ ∀ i, IsSeparable K (x i) := by
  obtain ⟨x, y, he⟩ := exists_sum_tmul_rank z
  let a (n : ℕ) i := x i ^ (p ^ n)
  let b (n : ℕ) i := y i ^ (p ^ n)
  have he' (n) : z = ∑ i, a n i ⊗ₜ[K] b n i :=
    (hz.pow_eq (pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero)).symm.trans
      (decomp_frob p he n)
  have eq (n) : leftSupport z = Submodule.span K (Set.range (a n)) := by
    have := Module.Finite.span_of_finite K (Set.finite_range (a n))
    apply Submodule.eq_of_le_of_finrank_le
    · conv_lhs => rw [he' n]
      exact leftSupport_le_span K (a n) (b n)
    · exact (finrank_range_le_card (a n)).trans (Fintype.card_fin _).le
  have ev : ∀ᶠ n in atTop, ∀ i, IsSeparable K (a n i) := eventually_all.mpr fun i =>
    eventually_separable p (leftSupport z) _ fun n => by rw [eq n]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := ev.exists
  exact ⟨_, _, he' n, hn⟩

theorem idempotent_eq_right (z : S ⊗[K] T) (hz : IsIdempotentElem z)
    (hsep : ∀ s : S, IsSeparable K s → s ∈ Set.range (algebraMap K S)) :
    ∃ t : T, z = 1 ⊗ₜ[K] t := by
  obtain ⟨x, y, he, hx⟩ := exists_separable_decomposition p z hz
  choose a ha using fun i => hsep _ (hx i)
  refine ⟨∑ i, a i • y i, he.trans ?_⟩
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ha, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

end Algebraic

variable {K S T P : Type*} [NormedField K] [NormedCommRing S] [NormedCommRing T] [NormedCommRing P]
  [NormedAlgebra K S] [NormedAlgebra K T]
  [IsUltrametricDist K] [IsUltrametricDist S] [IsUltrametricDist T]
  [CompleteSpace K] [CompleteSpace S] [CompleteSpace T]
  (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]

include p in
/-- Completion does not create new idempotents. -/
theorem idempotent_descends (l : S ⊗[K] T →+* P)
    (hi : Isometry l) (hd : DenseRange l) (e : P) (he : IsIdempotentElem e) :
    ∃ z : S ⊗[K] T, IsIdempotentElem z ∧ l z = e := by
  cases subsingleton_or_nontrivial P
  · exact ⟨0, by simp [IsIdempotentElem], Subsingleton.elim ..⟩
  have := charP_of_injective_ringHom (l.comp (algebraMap K _)).injective p
  have hp : Nat.Prime p := Fact.out
  obtain ⟨x, hx⟩ := hd.exists_dist_lt e zero_lt_one
  rw [dist_comm, dist_eq_norm_sub] at hx
  let u (n : ℕ) := x ^ (p ^ n)
  have lim : Tendsto (l ∘ u) atTop (𝓝 e) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)).congr fun n => ?_
    dsimp only [u, Function.comp_apply]
    rw [sub_pow_char_pow, map_pow, he.pow_eq (pow_ne_zero _ hp.ne_zero)]
  have hc : CauchySeq u := by
    rw [CauchySeq, ← hi.isUniformInducing.cauchy_map_iff, map_map]
    exact lim.cauchySeq
  obtain ⟨z, -, hz⟩ := exists_limit_of_bounded_rank u hc (rank x)
    (Eventually.of_forall (rank_frobenius_le p x))
  have hze : l z = e := tendsto_nhds_unique ((hi.continuous.tendsto z).comp hz) lim
  refine ⟨z, ?_, hze⟩
  suffices z * z - z = 0 from sub_eq_zero.mp this
  apply zero_of_norm_zero
  rw [← hi.norm_map_of_map_zero (map_zero _), map_sub, map_mul, hze, he.eq, sub_self, norm_zero]

end OAI.Analysis.Nonarchimedean.Tensor

namespace OAI.Analysis.Nonarchimedean.Tensor.IsPushout

variable {K S T P : Type*} [NormedField K] [NormedCommRing S] [NormedCommRing T] [NormedCommRing P]
  [NormedAlgebra K S]
  [IsUltrametricDist K] [IsUltrametricDist S] [IsUltrametricDist T] [IsUltrametricDist P]
  [CompleteSpace K] [CompleteSpace S] [CompleteSpace T] [CompleteSpace P]
  [NormOneClass S] [NormOneLeOne T]
  {g : K →+*₁ T} {i : S →+*₁ P} {j : T →+*₁ P}
  (h : IsPushout (ContractiveHom.algebraMap K S) g i j)
  (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]

open scoped Tensor

include h p

theorem idempotent_eq_right (hsep : ∀ s : S, IsSeparable K s → s ∈ Set.range (algebraMap K S))
    (e : P) (he : IsIdempotentElem e) :
    ∃ t : T, IsIdempotentElem t ∧ e = j t := by
  let := g.toNormedAlgebra
  obtain ⟨l, hi, hd, hl⟩ := h.exists_dense_isometry rfl rfl
  obtain ⟨z, hz, hze⟩ := Tensor.idempotent_descends p l.toRingHom hi hd e he
  obtain ⟨t, rfl⟩ := Tensor.idempotent_eq_right p z hz hsep
  change l _ = _ at hze
  rw [hl, map_one, one_mul] at hze
  refine ⟨t, h.isometry_right.injective ?_, hze.symm⟩
  rw [map_mul, hze, he.eq]

theorem idempotent_zero_or_one [NoZeroDivisors T]
    (hsep : ∀ s : S, IsSeparable K s → s ∈ Set.range (algebraMap K S))
    (e : P) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  obtain ⟨t, ht, rfl⟩ := h.idempotent_eq_right p hsep e he
  have : t * (t - 1) = 0 := by rw [mul_sub, mul_one, ht.eq, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · left; rw [h0, map_zero]
  · right; rw [sub_eq_zero.mp h1, map_one]

end OAI.Analysis.Nonarchimedean.Tensor.IsPushout
