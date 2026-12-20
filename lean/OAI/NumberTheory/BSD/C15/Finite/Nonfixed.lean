module

public import OAI.NumberTheory.RankCircuits.Place
import OAI.NumberTheory.RankCircuits.XL.North.Current
import OAI.NumberTheory.RankCircuits.XL.Seed.Swoop
import OAI.NumberTheory.RankCircuits.XL.Auto.PrimeFilter
import OAI.NumberTheory.RankCircuits.LT.Base.Good

/- This proof uses Jordan's derangement argument. -/

noncomputable section

namespace OAI.NumberTheory.BSD.C15
open RankCircuits RankCircuits.XL.North Filter Topology

section Jordan
open MulAction

variable (G X : Type*) [Group G] [MulAction G X] [IsPretransitive G X]
  [Finite X] [Nontrivial X]

private theorem derange_fin [Finite G] : ∃ g : G, ∀ x : X, g • x ≠ x := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite G
  obtain ⟨_⟩ := (pretransitive_iff_unique_quotient_of_nonempty G X).mp inferInstance
  by_contra! hall
  have h : ∑ _ : G, 1 < ∑ g : G, Fintype.card (fixedBy X g) := by
    refine Finset.sum_lt_sum (fun g _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
    · obtain ⟨x,hx⟩ := hall g
      exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
    · simpa using Fintype.one_lt_card (α := X)
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, Fintype.card_unique] at h
  simp at h

private theorem derange : ∃ g : G, ∀ x : X, g • x ≠ x := by
  let H := (toPermHom G X).range
  have : IsPretransitive H X := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := exists_smul_eq G x y
    exact ⟨⟨_,g,rfl⟩,hg⟩
  obtain ⟨⟨_,g,rfl⟩,hg⟩ := derange_fin H X
  exact ⟨g,hg⟩
end Jordan

private theorem detectQB {x : QB} (hx : x ∉ Set.range (algebraMap ℚ QB)) :
    ∃ᶠ q : Nat.Primes in cofinite, ∀ g : GQ,
      ‖via q (g x)‖ ≤ 1 ∧ ‖via q (g x)^q.val - via q (g x)‖ = 1 := by
  let X := MulAction.orbit GQ x
  have : Finite X := (locally_eval ℚ x).range_finite
  have : Nontrivial X := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at hx
    obtain ⟨g,hg⟩ := not_forall.mp hx
    exact ⟨⟨⟨g x,g,rfl⟩,⟨x,1,rfl⟩,fun h => hg (congrArg Subtype.val h)⟩⟩
  obtain ⟨g,hg⟩ := derange GQ X
  let : Chebot := RankCircuits.XL.Seed.swoop.2.2
  have hn : ∀ᶠ u in 𝓝 g, ∀ y : X, u y ≠ (y:QB) := by
    refine eventually_all.mpr fun y => ?_
    filter_upwards [eventually_eval ℚ g y] with u hu he
    exact hg y (Subtype.ext (hu.symm.trans he))
  have hf : ∃ᶠ q in cofinite, ∃ t : GQ, ∀ y : X, (t * loc q (frob q) * t⁻¹) y ≠ (y:QB) :=
    RankCircuits.XL.Auto.frequently_primes.mpr (Chebot.often g _ hn)
  have hi : ∀ᶠ q in cofinite, ∀ y : X, ‖via q y‖ ≤ 1 :=
    eventually_all.mpr fun y => LT.via_late y
  have hs : ∀ᶠ q in cofinite, ∀ y z : X, (y:QB) ≠ z → ‖via q y - via q z‖ = 1 := by
    refine eventually_all.mpr fun y => eventually_all.mpr fun z => ?_
    by_cases h : (y:QB) = z
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    filter_upwards [LT.via_eq_late (sub_ne_zero.mpr h)] with q hq _
    rwa [← map_sub]
  refine (hf.and_eventually (hi.and hs)).mono ?_
  rintro q ⟨⟨t,ht⟩,hi,hs⟩ k
  let y : X := ⟨k x,k,rfl⟩
  have hn : loc q (frob q) y ≠ (y:QB) := fun he => ht (t • y) (by
    change (t * _ * _) (t y) = t y
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    simp [he])
  have h1 := hs (loc q (frob q) • y) y hn
  change ‖via q (loc q (frob q) y) - via q y‖ = 1 at h1
  rw [via_loc] at h1
  refine ⟨hi y, ?_⟩
  change ‖via q y ^ q.val - via q y‖ = 1
  have hlt : ‖via q y ^ q.val - frob q (via q y)‖ <
      ‖frob q (via q y) - via q y‖ := by
    rw [h1, norm_sub_rev]
    exact froben_frob q _ (hi y)
  rw [IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub _ _ _ hlt.ne,
    max_eq_right hlt.le, h1]

private theorem emb (q : Nat.Primes) :
    ∃ j : QL q →+* Cp q, ∀ y, ‖j y‖ = ‖y‖ := by
  -- As in SF.Ram (Pad/North).
  let e : QL q ≃ₐ[ℚ_[q.val]] PadicAlgCl q.val := IsAlgClosure.equiv ..
  refine ⟨(algebraMap _ _).comp e.toAlgHom.toRingHom, fun y => ?_⟩
  change ‖algebraMap _ _ (e y)‖ = _
  rw [norm_algebraMap, norm_one, mul_one, NormedAlgebra.norm_eq_spectralNorm ℚ_[q.val],
      NormedAlgebra.norm_eq_spectralNorm ℚ_[q.val]]
  simp [spectralNorm]

/-- An irrational algebraic number is detected at arbitrarily large
primes, uniformly over embeddings above each detecting prime. -/
public theorem frequently_detect {α : ℂ} (ha : IsAlgebraic ℚ α)
    (hirr : ¬ ∃ r : ℚ, (r:ℂ) = α) :
    ∃ᶠ q : Nat.Primes in cofinite,
      ∀ e : ℂ →+* Cp q, ‖e α‖ ≤ 1 ∧ ‖e (α ^ q.val - α)‖ = 1 := by
  obtain ⟨x, rfl⟩ := descends QB (ha.tower_top QB)
  have hx : x ∉ Set.range (algebraMap ℚ QB) := by
    rintro ⟨r,rfl⟩
    exact hirr ⟨r, by simp⟩
  refine (detectQB hx).mono ?_
  intro q hq e
  obtain ⟨j,hj⟩ := emb q
  let : Algebra QB (Cp q) := (j.comp (via q)).toAlgebra
  let g := e.toRatAlgHom.restrictNormal' QB
  have he : e (algebraMap QB ℂ x) = j (via q (g x)) :=
    (e.toRatAlgHom.restrictNormal_commutes QB x).symm
  rw [map_sub, map_pow, he, hj, ← map_pow, ← map_sub, hj]
  exact hq g

end OAI.NumberTheory.BSD.C15
