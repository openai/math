module

public import OAI.NumberTheory.Transcendence.Geo.QC.Finite
import Mathlib.RingTheory.LocalRing.Module

/-!
# Split stalk maps

Openness and a criterion over a coefficient field.
-/

noncomputable section
open Filter Function IsLocalRing Module

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R}

/-- For example, one can check splitting at closed points. -/
public lemma Hom.isOpen_splitAt (f : M.Hom N) (hm : M.FT) (hn : N.FP) :
    IsOpen {x : X | ∃ u, u ∘ₗ f x = LinearMap.id} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨u, hu⟩
  obtain ⟨g, hg, rfl⟩ := (hn x).exists_homRegAt u
  filter_upwards [(hm x).eventually_eq (hg.comp (f.homRegAt x))
    ((Hom.id M).homRegAt x) hu] with y hy
  exact ⟨g y, hy⟩

end OAI.NumberTheory.Transcendence.ModSh

namespace IsLocalRing

variable {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

open scoped TensorProduct

open TensorProduct

private lemma mod_zero (I : Ideal R) (x : M) :
    (1 : R ⧸ I) ⊗ₜ[R] x = 0 ↔ x ∈ I • (⊤ : Submodule R M) := by
  rw [← (quotTensorEquivQuotSMul M I).injective.eq_iff, quotTensorEquivQuotSMul_mk_one_tmul,
    map_zero, Submodule.Quotient.mk_eq_zero]

private lemma mod_inj (I : Ideal R) (f : M →ₗ[R] N) :
    Injective (f.lTensor (R ⧸ I)) ↔
      ∀ x, f x ∈ I • (⊤ : Submodule R N) → x ∈ I • (⊤ : Submodule R M) := by
  simp only [injective_iff_map_eq_zero, ← mod_zero, ← LinearMap.lTensor_tmul]
  refine ⟨fun h x => h _, fun h u => ?_⟩
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ (quotTensorEquivQuotSMul M I u)
  rw [← quotTensorEquivQuotSMul_mk_one_tmul] at hx
  rw [← (quotTensorEquivQuotSMul M I).injective hx]
  exact h x

variable [IsLocalRing R]

public lemma split_injective_iff_mod
    [Module.Finite R M] [Module.Finite R N] [Free R N] (f : M →ₗ[R] N) :
    (∃ u, u ∘ₗ f = LinearMap.id) ↔
      ∀ x, f x ∈ maximalIdeal R • (⊤ : Submodule R N) →
        x ∈ maximalIdeal R • (⊤ : Submodule R M) :=
  (split_injective_iff_lTensor_residueField_injective f).trans (mod_inj _ f)

variable {ι : Type*} [Fintype ι] {k : Type*} [Field k]

/-- Test splitting over a chosen coefficient field at a point. -/
public lemma split_linearCombination_iff
    [Module.Finite R M] [Free R M]
    (i : k →+* R) (hi : ∀ a : R, ∃ b, a - i b ∈ maximalIdeal R)
    (v : ι → M) :
    (∃ u, u ∘ₗ Finsupp.linearCombination R v = LinearMap.id) ↔
      ∀ c : ι → k,
        (∑ j, i (c j) • v j) ∈ maximalIdeal R • (⊤ : Submodule R M) →
          c = 0 := by
  rw [split_injective_iff_mod]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_fintype _
    (fun j a : _ => (a : R) • v j) (fun _ => zero_smul ..)]
  constructor
  · intro h c hc
    let x : ι →₀ R := Finsupp.equivFunOnFinite.symm (i ∘ c)
    specialize h x hc
    ext j
    change c j = 0
    by_contra hn
    have hj : i (c j) ∈ maximalIdeal R := by
      have hle : maximalIdeal R • (⊤ : Submodule R (ι →₀ R)) ≤
          Submodule.comap (Finsupp.lapply j) (maximalIdeal R) :=
        Submodule.smul_le.mpr (fun r hr _ _ => Ideal.mul_mem_right _ _ hr)
      exact hle h
    exact notMem_maximalIdeal.mpr ((isUnit_iff_ne_zero.mpr hn).map i) hj
  · intro h x hx
    choose c hc using fun j => hi (x j)
    have hc0 : c = 0 := by
      apply h
      refine (Submodule.sub_mem_iff_right _ hx).mp ?_
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      rw [← sub_smul]
      exact Submodule.smul_mem_smul (hc j) Submodule.mem_top
    subst c
    simp only [Pi.zero_apply, map_zero, sub_zero] at hc
    rw [← x.sum_single, Finsupp.sum]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    simpa using Submodule.smul_mem_smul (hc j)
      (show Finsupp.single j (1:R) ∈ (⊤ : Submodule R (ι →₀ R)) from Submodule.mem_top)

end IsLocalRing
