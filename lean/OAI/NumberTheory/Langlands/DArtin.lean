module

public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.StageFrob
public import OAI.NumberTheory.Langlands.LieQuotient.ArtinEquiv
public import OAI.NumberTheory.Langlands.FrobLaw
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.PointRestrict

/-! Artin images of stabilizers and Frobenius. -/

public section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] [ArtinContact K]

namespace PlacePt

variable (x : PlacePt K) (F : GField) (v : FinPlace F) (hv : x.place F.base = v)

include hv

lemma pitchPoint_mem_DOn_artin (j : ℤ) (g : F.G) :
    v.pitchPoint j g ∈ x.DOn (GalCompact.artin K F) ↔ v.IsFrobPow g j := by
  by_cases h : v.pitchPoint j g = 1
  · obtain ⟨rfl,rfl⟩ := v.pitchPoint_eq_one.mp h
    rw [h, v.isFrobPow_zero]
    simp
  refine ((x.good_contactOn _).support h).symm.trans ?_
  rw [ArtinContact.prime x F v hv,
      v.mem_support_primeLambda, and_iff_left h]
  simp [v.pitchPoint_inj]

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] [ArtinContact K] in
private lemma rational_eq_of_place :
    x.rational = FinPlace.ratEquiv.symm v.p := by
  rw [← x.restrict_rational F.base, hv, Place.restrict_finite, v.restrict_rat]

lemma one_mem_DOn_artin (g : F.G) :
    (1, g) ∈ x.DOn (GalCompact.artin K F) ↔ g ∈ v.inertia ℚ := by
  simpa [FinPlace.pitchPoint, FinPlace.isFrobPow_zero] using x.pitchPoint_mem_DOn_artin F v hv 0 g

end PlacePt

namespace LieQuotient

variable (K)

theorem good_artin (F : GField) (p : Nat.Primes) :
    (artin K F).Good p ↔ p ∉ ramPrimes F := by
  rw [good_iff, kernel_artin, notMem_ramPrimes]
  constructor
  · rintro h v rfl
    obtain ⟨x,hx⟩ := PlacePt.place_surjective K F.base v
    rw [← v.card_inertia ℚ, Subgroup.card_eq_one]
    refine le_bot_iff.mp (fun g hg ↦ ?_)
    obtain ⟨⟨t,k⟩,hk,he⟩ := (x.one_mem_DOn_artin F v hx g).mpr hg
    change (t, GalCompact.artin K F k) = (1, g) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact h x (x.rational_eq_of_place F v hx) k hk
  · intro h x hx k hk
    have he := (x.restrict_rational F.base).trans hx
    cases hv : x.place F.base with
    | infinite => rw [hv, Place.restrict_infinite] at he; contradiction
    | finite v =>
      rw [hv, Place.restrict_finite, v.restrict_rat, Place.finite_inj, Equiv.apply_eq_iff_eq] at he
      have hi := (x.one_mem_DOn_artin F v hv (GalCompact.artin K F k)).mp ⟨(1,k), hk, rfl⟩
      rw [Subgroup.card_eq_one.mp ((v.card_inertia ℚ).trans (h v he))] at hi
      exact hi

theorem artin_frob (F : GField) (v : FinPlace F) (h : (artin K F).Good v.p) :
    IsConj (artinEquiv K F ((artin K F).stageFrob v.p)) (v.arFrob ℚ) := by
  obtain ⟨x,hx⟩ := PlacePt.place_surjective K F.base v
  have hy := x.rational_eq_of_place F v hx
  suffices he : artinEquiv K F ((artin K F).proj x.displacement) = v.arFrob ℚ by
    rw [← he]
    exact (artinEquiv K F).toMulEquiv.toMonoidHom.map_isConj (h.isConj_stageFrob hy)
  have hv : v.IsFrobPow (v.arFrob ℚ) 1 := by simpa using v.isFrobPow_arFrob 1
  obtain ⟨⟨t,k⟩,hk,he⟩ := (x.pitchPoint_mem_DOn_artin F v hx _ _).mpr hv
  have ⟨ht,hg⟩ := Prod.mk.inj he
  change t = _ at ht
  subst t
  rw [goodPrime.displacement_eq h hy (k := k), artinEquiv_proj]
  · exact hg
  · simp [FinPlace.q_rat, logPrime] at hk ⊢
    exact hk

end LieQuotient
end OAI.NumberTheory.Langlands
