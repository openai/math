module

public import OAI.AlgebraicGeometry.Langlands.DimDefs

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# A curve criterion
-/

public section

namespace OAI.AlgebraicGeometry.Langlands

variable {R : Type*} [CommRing R]


lemma domain_of_local [Nontrivial R] [IsNoetherianRing R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hl : ∀ m : Ideal R, ∀ _ : m.IsMaximal, IsDomain (Localization.AtPrime m)) :
    IsDomain R := by
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨?_⟩
  intro a b hab
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R b)
  have hi : IsIdempotentElem I := by
    refine Ideal.eq_of_localization_maximal fun m hm => ?_
    have := hl m hm
    let f := algebraMap R (Localization.AtPrime m)
    rw [Ideal.map_mul]
    change I.map f * I.map f = I.map f
    by_cases hb : f b = 0
    · obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp hb
      have ht : I.map f = ⊤ := Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem f (show s.val ∈ I from hs)) (IsLocalization.map_units _ s)
      simp [ht]
    · have ht : I.map f = ⊥ := by
        refine bot_unique (Ideal.map_le_iff_le_comap.mpr fun r hr => ?_)
        change f r = 0
        exact (mul_eq_zero.mp (by rw [← map_mul, show r * b = 0 from hr,map_zero])).resolve_right hb
      simp [ht]
  obtain ⟨e,he,he'⟩ := (I.isIdempotentElem_iff_of_fg (IsNoetherian.noetherian _)).mp hi
  rcases h e he with rfl|rfl
  · left; simpa [he'] using (show a ∈ I from hab)
  · right
    have : (1:R) * b = 0 := show 1 ∈ I by simp [he']
    simpa


open IsLocalRing

lemma domain_of_principal [IsNoetherianRing R] [IsLocalRing R]
    (hh : (maximalIdeal R).height ≠ 0) (hp : (maximalIdeal R).IsPrincipal) :
    IsDomain R := by
  have h0 : ¬ (maximalIdeal R).height ≤ (0:ℕ) := by simpa
  rw [Ideal.height_le_iff] at h0
  push Not at h0
  obtain ⟨p,pp,hlt,-⟩ := h0
  obtain ⟨⟨a,ha⟩⟩ := hp
  have han : a ∉ p := fun hn => hlt.not_ge (by
    rw [ha]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hn)
  have hb : p = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
      (IsNoetherian.noetherian _) (fun x hx => ?_) (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (ha ▸ hlt.le hx)
    exact Ideal.mul_mem_mul (by rw [ha]; exact Ideal.mem_span_singleton_self _)
      ((pp.mem_or_mem hx).resolve_left han)
  subst p
  exact @NoZeroDivisors.to_isDomain _ _ _ ⟨fun h => pp.mem_or_mem h⟩


namespace Affinoid

variable [IsDomain R]

lemma PureDim.not_isField (h : PureDim R 1) : ¬ IsField R := by
  rw [Ring.isField_iff_maximal_bot]
  intro h'
  simpa using h _ h'

lemma PureDim.dimensionLEOne (h : PureDim R 1) : Ring.DimensionLEOne R := by
  constructor
  intro p hp pp
  obtain ⟨m,hm,hpm⟩ := Ideal.exists_le_maximal p pp.ne_top
  obtain hlt | rfl := lt_or_eq_of_le hpm
  · have hph := Ideal.height_le_iff.mp (h m hm).le p pp hlt
    simp at hph
    exact (hp hph).elim
  exact hm

lemma pureDim_one [Ring.DimensionLEOne R] (h : ¬ IsField R) : PureDim R 1 := by
  intro m hm
  have hn : m.height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact fun he => h (Ring.isField_iff_maximal_bot.mpr (he ▸ hm))
  apply le_antisymm
  · rw [Ideal.height_le_iff]
    intro q hq hlt
    rw [Ring.DimensionLEOne.eq_bot_of_lt _ _ hlt, Ideal.height_bot]
    simp
  · by_contra! he
    exact hn (by simpa [-Ideal.height_eq_zero_iff_eq_bot] using he)

end Affinoid

namespace Berk.IsCurve

lemma domain (h : IsCurve R) : IsDomain R :=
  h.1.toIsDomain

lemma pure (h : IsCurve R) : Affinoid.PureDim R 1 := by
  have := h.1
  exact Affinoid.pureDim_one h.2

lemma principal (h : IsCurve R) (m : Ideal R) [m.IsPrime] :
    (maximalIdeal (Localization.AtPrime m)).IsPrincipal := by
  have := h.1
  exact maximalIdeal_isPrincipal_of_isDedekindDomain _

lemma of_normal [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (hd : Affinoid.PureDim R 1) : IsCurve R := by
  have := hd.dimensionLEOne
  have : IsDedekindRing R := ⟨⟩
  exact ⟨⟨⟩, hd.not_isField⟩

lemma of_local [Nontrivial R] [IsNoetherianRing R] (hd : Affinoid.PureDim R 1)
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hp : ∀ m : Ideal R, ∀ _ : m.IsMaximal,
      (maximalIdeal (Localization.AtPrime m)).IsPrincipal) :
    IsCurve R := by
  have : IsDomain R := by
    refine domain_of_local h fun m hm => domain_of_principal ?_ (hp m hm)
    rw [← Localization.AtPrime.map_eq_maximalIdeal,
      IsLocalization.height_map_of_disjoint m.primeCompl m, hd m hm]
    · simp
    · exact Set.disjoint_left.mpr fun _ hx hy => hx hy
  have := hd.dimensionLEOne
  have : IsDedekindDomain R := by
    rw [isDedekindDomain_iff_isDiscreteValuationRing_atPrime]
    refine ⟨inferInstance, ?_⟩
    intro m hm pm
    exact ((IsDiscreteValuationRing.TFAE _ (IsLocalization.AtPrime.not_isField R hm _)).out
      1 5).mpr (hp _ (pm.isMaximal hm))
  exact ⟨inferInstance, hd.not_isField⟩

end Berk.IsCurve

end OAI.AlgebraicGeometry.Langlands
