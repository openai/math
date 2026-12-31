module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.AnalyticLocalization
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs
public import Mathlib.RingTheory.Jacobson.Ring

import OAI.AlgebraicGeometry.Langlands.TateAlg.PolyFlat
import OAI.AlgebraicGeometry.Langlands.Affinoid.DomainFlat
import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Height at maximal ideals
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable (K) in
include K in
lemma exists_max_avoiding (p : Ideal A) (hp : p.IsPrime) (a : A) (ha : a ∉ p) :
    ∃ m : Ideal A, m.IsMaximal ∧ p ≤ m ∧ a ∉ m := by
  have := isClosed K p
  obtain ⟨x,hx⟩ := Berk.exists_generic K (A := A ⧸ p)
  let q := Ideal.Quotient.mkₐ K p
  obtain ⟨V,hv,⟨B,f,h⟩,hs⟩ := exists_region K
    ((isOpen_ne_fun (Berk.continuous_eval (q a)) continuous_const).mem_nhds
      (show x (q a) ≠ 0 from fun he => ha (Ideal.Quotient.eq_zero_iff_mem.mp (hx _ he))))
  have hu := Berk.isUnit K (a := f (q a)) fun y => hs (h.mem y)
  obtain ⟨y,_⟩ := h.surj (mem_of_mem_nhds hv)
  have := y.nontrivial
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  refine ⟨_, isMaximal_comap (f.comp q) m hm, fun b hb => ?_, fun hn => ?_⟩
  · change f (q b) ∈ m
    rw [show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
    exact m.zero_mem
  · exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hn hu)


variable (K A) in
include K in
lemma isJacobsonRing : IsJacobsonRing A := by
  refine isJacobsonRing_iff_prime_eq.mpr fun p hp =>
    le_antisymm (fun a ha => ?_) Ideal.le_jacobson
  by_contra hn
  obtain ⟨m,hm,hle,hne⟩ := exists_max_avoiding K p hp a hn
  have : p.jacobson ≤ m := sInf_le ⟨hle,hm⟩
  exact hne (this ha)

variable {R : Type} [CommRing R]

lemma IsAnalyticLocalization.height [Algebra K R] [IsNoetherianRing R]
    {f : R →ₐ[K] B} (h : IsAnalyticLocalization f) (m : Ideal B) (hm : m.IsMaximal) :
    m.height = (m.comap f).height := by
  let := f.toAlgebra
  have := isNoetherianRing K B
  have : Module.Flat R B := h.flat
  have : (m.under R).map (algebraMap R B) = m := h.map_comap m hm
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (m.under R) m, this]
  change _ = (m.under R).height
  simp

lemma IsDom.height {U} {f : A →ₐ[K] B} (h : IsDom U f) (m : Ideal B) (hm : m.IsMaximal) :
    m.height = (m.comap f).height := by
  have := isNoetherianRing K A
  exact h.isAnalyticLocalization.height m hm

lemma PureDim.dom {d} (hd : PureDim A d) {U} {f : A →ₐ[K] B} (h : IsDom U f) :
    PureDim B d :=
  fun m hm => (h.height m hm).trans (hd _ (isMaximal_comap f m hm))


section Poly

private lemma change_height {S T : Type} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    {d : ℕ∞} (e : S ≃ₐ[R] T)
    (h : ∀ (m : Ideal T), m.IsMaximal → m.height = (m.under R).height + d) (m : Ideal S)
    (hm : m.IsMaximal) : m.height = (m.under R).height + d := by
  let m' := m.comap e.symm.toRingEquiv
  have he : m'.under R = m.under R := by
    ext r
    change e.symm (algebraMap R _ r) ∈ m ↔ _
    rw [AlgEquiv.commutes]
    rfl
  have hm' : m'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
  rw [←he, ← h m' hm']
  exact (e.symm.toRingEquiv.height_comap m).symm


lemma mv_height [IsJacobsonRing R] [IsNoetherianRing R] {σ : Type} [Finite σ]
    (m : Ideal (MvPolynomial σ R)) (hm : m.IsMaximal) :
    m.height = (m.under R).height + Nat.card σ := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    rw [← Nat.card_congr e]
    exact change_height (MvPolynomial.renameEquiv R e.symm) ih m hm
  | h_empty =>
    refine change_height (MvPolynomial.isEmptyAlgEquiv R _) (fun p hp => ?_) m hm
    simp [Ideal.under]
  | @h_option σ _ ih =>
    refine change_height (MvPolynomial.optionEquivLeft R _) (fun p hp => ?_) m hm
    rw [Polynomial.height_eq_height_add_one (p.under (MvPolynomial σ R)),
      ih (p.under (MvPolynomial σ R)) (Polynomial.isMaximal_comap_C_of_isJacobsonRing p)]
    simp [Nat.card_eq_fintype_card, add_assoc]

end Poly

variable {σ : Type} [Finite σ]

variable (K) in
include K in
lemma tate_height (m : Ideal (TateAlg σ A)) (hm : m.IsMaximal) :
    m.height = (m.under A).height + Nat.card σ := by
  have := isNoetherianRing K A
  have := isJacobsonRing K A
  let f := (TateAlg.ofPoly (A := A) (σ := σ)).restrictScalars K
  have he : (m.comap f).under A = m.under A := by
    ext a
    change TateAlg.ofPoly (algebraMap A _ a) ∈ m ↔ _
    rw [AlgHom.commutes]
    rfl
  rw [(TateAlg.localization_ofPoly K A σ).height m hm,
    mv_height _ (isMaximal_comap f m hm), he]


variable (K σ) in
include K in
lemma PureDim.tate {d} (hd : PureDim A d) : PureDim (TateAlg σ A) (d + Nat.card σ) := by
  intro m hm
  have hm' : (m.under A).IsMaximal := isMaximal_comap (IsScalarTower.toAlgHom K A _) m hm
  rw [tate_height K m hm, hd _ hm', Nat.cast_add]

lemma PureDim.field (F : Type*) [Field F] : PureDim F 0 := by
  intro m hm
  rw [show m = ⊥ from (eq_bot_or_eq_top m).resolve_right hm.ne_top, Ideal.height_bot, Nat.cast_zero]

variable (K σ) in
lemma pureDim_tate : PureDim (TateAlg σ K) (Nat.card σ) := by
  simpa using PureDim.tate K σ (.field K)

lemma PureDim.unique [Nontrivial R] {d e} (h : PureDim R d) (h' : PureDim R e) : d = e := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  exact_mod_cast (h m hm).symm.trans (h' m hm)

end OAI.AlgebraicGeometry.Langlands.Affinoid
