module

public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import OAI.AlgebraicGeometry.Langlands.JetFlat
public import Mathlib.RingTheory.Noetherian.Basic

import OAI.AlgebraicGeometry.Langlands.AffinoidNullstellensatz
import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import OAI.AlgebraicGeometry.Langlands.FiniteModel
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Finiteness.NilpotentKer

/-!
# Analytic localization

A common universal property for affinoid domains and analytification.
It implies flatness via jets.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Ideal.Quotient

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable {R : Type} [CommRing R] [Algebra K R]

/-- Epi in the sense of affinoids, moreover existence of lifts can be tested after
base change by any morphism surjective on spectra. -/
structure IsAnalyticLocalization {A : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) : Prop where
  ext {X : Type} [NormedCommRing X] [NormedAlgebra K X] [IsUltrametricDist X]
    [CompleteSpace X] [Affinoid K X] {g g' : A →ₐ[K] X} :
    g.comp f = g'.comp f → g = g'
  lifts {X : Type} [NormedCommRing X] [NormedAlgebra K X] [IsUltrametricDist X]
    [CompleteSpace X] [Affinoid K X] {Y : Type} [NormedCommRing Y] [NormedAlgebra K Y]
    [IsUltrametricDist Y] [CompleteSpace Y] [Affinoid K Y]
    (i : X →ₐ[K] Y) (hi : Function.Surjective (Berk.map i))
    (g : R →ₐ[K] X) (h : A →ₐ[K] Y) (eq : i.comp g = h.comp f) :
    ∃ l : A →ₐ[K] X, l.comp f = g

lemma finite_quotient_comap (f : R →ₐ[K] B) (m : Ideal B) (hm : m.IsMaximal) :
    Module.Finite K (R ⧸ m.comap f) := by
  have := finite_quotient K m hm
  let g := Ideal.quotientMapₐ (I := m.comap f) m f le_rfl
  refine Module.Finite.of_injective g.toLinearMap ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨r,rfl⟩ := mk_surjective x
  exact eq_zero_iff_mem.mpr (show f r ∈ m from eq_zero_iff_mem.mp hx)

lemma isMaximal_comap (f : R →ₐ[K] B) (m : Ideal B) (hm : m.IsMaximal) :
    (m.comap f).IsMaximal := by
  have := finite_quotient_comap f m hm
  rw [maximal_ideal_iff_isField_quotient]
  exact isField_of_isIntegral_of_isField' (Field.toIsField K)

namespace IsAnalyticLocalization

lemma comp {A : Type} [CommRing A] [Algebra K A] {B : Type} [CommRing B] [Algebra K B]
    {f : R →ₐ[K] A} {g : A →ₐ[K] B}
    (hg : IsAnalyticLocalization g) (hf : IsAnalyticLocalization f) :
    IsAnalyticLocalization (g.comp f) := by
  constructor
  · exact fun he => hg.ext (hf.ext he)
  · intro X _ _ _ _ _ Y _ _ _ _ _ i hi q r he
    obtain ⟨l,rfl⟩ := hf.lifts i hi q (r.comp g) he
    obtain ⟨l',rfl⟩ := hg.lifts i hi l r (hf.ext he)
    exact ⟨_,rfl⟩

variable {f : R →ₐ[K] B}

lemma quotient_bijective (h : IsAnalyticLocalization f) (I : Ideal R)
    (l : B →ₐ[K] R ⧸ I) (hl : l.comp f = mkₐ K _) :
    Function.Bijective (Ideal.quotientMapₐ (I := I) (I.map f) f Ideal.le_comap_map) := by
  let μ := Ideal.quotientMapₐ (I := I) (I.map f) f Ideal.le_comap_map
  have := Affinoid.isClosed K (I.map f)
  have hμ : μ.comp l = mkₐ K _ := by
    apply h.ext
    rw [AlgHom.comp_assoc,hl]
    ext; rfl
  constructor
  · have he : I.map f ≤ RingHom.ker l := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change l.comp f a = 0
      rw [hl,mkₐ_eq_mk]
      exact eq_zero_iff_mem.mpr ha
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := mk_surjective x
    have ha : l.comp f a = 0 := he (show f a ∈ I.map f from eq_zero_iff_mem.mp hx)
    rwa [hl] at ha
  · intro x
    obtain ⟨b,rfl⟩ := mk_surjective x
    exact ⟨l b,DFunLike.congr_fun hμ b⟩



variable [IsNoetherianRing R]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma finite_pow (I : Ideal R) [Module.Finite K (R ⧸ I)] (n : ℕ) :
    Module.Finite K (R ⧸ I^n) := by
  by_cases hn : n = 0
  · rw [hn,pow_zero,Ideal.one_eq_top]
    infer_instance
  refine Module.finite_of_surjective_of_ker_le_nilradical (factorₐ K (Ideal.pow_le_self hn))
    (factor_surjective (Ideal.pow_le_self hn)) ?_ (IsNoetherian.noetherian _)
  intro x hx
  obtain ⟨a,rfl⟩ := mk_surjective x
  have ha : a ∈ I := eq_zero_iff_mem.mp hx
  rw [mem_nilradical]
  exact ⟨n, by rw [← map_pow]; exact eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)⟩


lemma jet_lift (h : IsAnalyticLocalization f) (m : Ideal B) (hm : m.IsMaximal) (n : ℕ) :
    ∃ l : B →ₐ[K] R ⧸ (m.comap f)^n, l.comp f = mkₐ K _ := by
  let I := m.comap f
  have := finite_quotient_comap f m hm
  have := finite_pow (K := K) I n
  obtain ⟨M⟩ := model_finite (Algebra.ofId K (R ⧸ I^n))
    (RingHom.finite_algebraMap.mpr inferInstance)
  let := M.normed
  let := M.alg
  have := M.ultra
  have := M.complete
  have := M.aff
  have := Affinoid.isClosed K (m^n)
  have := finite_quotient_pow K m hm n
  let i : R ⧸ I^n →ₐ[K] B ⧸ m^n := Ideal.quotientMapₐ _ f (comap_pow_le f.toRingHom m n)
  refine h.lifts i ?_ _ (mkₐ K _) (by ext; rfl)
  have hi : i.Finite := by
    let := i.toAlgebra
    have : IsScalarTower K (R ⧸ I^n) (B ⧸ m^n) := .of_algebraMap_eq (fun x => (i.commutes x).symm)
    exact Module.Finite.of_restrictScalars_finite K _ _
  refine fun x => (Berk.mem_range_finite i hi x).mpr ?_
  intro r hr
  obtain ⟨a,rfl⟩ := mk_surjective r
  by_cases hn : n = 0
  · rw [eq_zero_iff_mem.mpr (by simp [hn]), map_zero]
  have ha : a ∈ I := show f a ∈ m from Ideal.pow_le_self hn (eq_zero_iff_mem.mp hr)
  refine eq_zero_of_pow_eq_zero (n := n) ?_
  rw [← map_pow, ← map_pow, eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n), map_zero]

private lemma jets_aux (h : IsAnalyticLocalization f) (m : Ideal B) (hm : m.IsMaximal)
    (n : ℕ) (I : Ideal R) (hI : I = (m.comap f)^n) (J : Ideal B) (hJ : J = I.map f)
    (hle : I ≤ J.comap f) :
    Function.Bijective (Ideal.quotientMapₐ J f hle) := by
  subst J I
  obtain ⟨l,hl⟩ := h.jet_lift m hm n
  exact h.quotient_bijective _ l hl

lemma map_comap (h : IsAnalyticLocalization f) (m : Ideal B) (hm : m.IsMaximal) :
    (m.comap f).map f = m := by
  have e := h.jets_aux m hm 1 (m.comap f) (by simp) _ rfl Ideal.le_comap_map
  have hm' := isMaximal_comap f m hm
  have : ((m.comap f).map f).IsMaximal := by
    rw [maximal_ideal_iff_isField_quotient] at hm' ⊢
    exact (AlgEquiv.ofBijective _ e).symm.toRingEquiv.toMulEquiv.isField hm'
  exact this.eq_of_le hm.ne_top Ideal.map_comap_le

lemma jets (h : IsAnalyticLocalization f) (m : Ideal B) (hm : m.IsMaximal) (n : ℕ) :
    Function.Bijective (Ideal.quotientMapₐ _ f (comap_pow_le f.toRingHom m n)) :=
  h.jets_aux m hm n _ rfl _ (by rw [Ideal.map_pow, h.map_comap m hm]) _


lemma flat (h : IsAnalyticLocalization f) : f.Flat := by
  have := isNoetherianRing K B
  exact flat_of_jets f.toRingHom h.jets

end IsAnalyticLocalization
end OAI.AlgebraicGeometry.Langlands.Affinoid
