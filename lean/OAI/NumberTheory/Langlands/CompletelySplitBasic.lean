module

public import OAI.NumberTheory.Langlands.CompletelySplit
public import OAI.NumberTheory.Langlands.FinPlace.LabelFiber
public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
public import OAI.NumberTheory.Langlands.DegreeOne

import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram

/-!
# Unramified outside finitely many places; degree-one filter under restriction
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.Filter _root_.NumberField

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

namespace FinPlace

lemma eventually_absRamIdx :
    ∀ᶠ v : FinPlace K in cofinite, v.absRamIdx = 1 := by
  let i := algebraMap ℚ K
  filter_upwards [almost_every_ramIdx i] with v h
  rw [← v.absRamIdx_mul_ramIdxOf (show v.restrict i = _ from rfl), absRamIdx_rat, h, mul_one]

variable {K L}

lemma tendsto_restrict (i : K →+* L) :
    Tendsto (fun w : FinPlace L ↦ w.restrict i) cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton (finite_fiber i)

lemma q_eq_p_iff_resDeg {v : FinPlace K} : v.q = v.p.val ↔ v.resDeg = 1 := by
  rw [v.q_eq]
  nth_rw 2 [← pow_one v.p.val]
  exact (pow_right_strictMono₀ v.p.property.one_lt).injective.eq_iff

lemma degreeOne_restrict (i : K →+* L) {w : FinPlace L} (hw : w.q = w.p.val) :
    (w.restrict i).q = (w.restrict i).p.val ∧ w.inertiaDegOf i = 1 := by
  rw [q_eq_p_iff_resDeg] at hw ⊢
  exact mul_eq_one.mp ((resDeg_mul_inertiaDegOf rfl).trans hw)

end FinPlace

variable {K L}

lemma tendsto_degreeOne_restrict (i : K →+* L) :
    Tendsto (fun w ↦ w.restrict i) (degreeOne L) (degreeOne K) :=
  tendsto_inf.2 ⟨(FinPlace.tendsto_restrict i).mono_left degreeOne_le_cofinite,
    tendsto_principal.2 (eventually_degreeOne.mono fun _ hw ↦ (FinPlace.degreeOne_restrict i hw).1)⟩

end OAI.NumberTheory.Langlands
end

/-!
# Basic criteria for complete splitting via embeddings
-/

public section

namespace OAI.NumberTheory.Langlands

variable {F K A : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]

namespace FinPlace

open Analysis.Langlands

variable {v : FinPlace F}

/-- Absolute local degree one. -/
def Split (v : FinPlace F) : Prop := absDegree v.Comp = 1

lemma split_iff_absDegree : v.Split ↔ absDegree v.Comp = 1 := Iff.rfl

lemma split_iff : v.Split ↔ v.q = v.p.val ∧ v.absRamIdx = 1 := by
  rw [Split, v.absDegree_comp, mul_eq_one, q_eq_p_iff_resDeg, and_comm]

lemma Split.q_eq_p (h : v.Split) : v.q = v.p.val :=
  (split_iff.mp h).1

lemma Split.exists_padic (h : v.Split) (hp : v.p.val = p) :
    ∃ σ : F →+* ℚ_[p], ∀ x, ‖σ x‖ = v.toPlace.abv x := by
  let := padicAlgebra p v.Comp (by
    rw [← hp, ← v.resChar_comp]; exact norm_resChar _)
  let e := RingEquiv.ofBijective (algebraMap ℚ_[p] v.Comp)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      ((absDegree_eq_padic_finrank p _).symm.trans h))
  refine ⟨e.symm.toRingHom.comp (algebraMap F v.Comp), fun x ↦ ?_⟩
  rw [← norm_algebraMap'' (L := v.Comp)]
  change ‖e (e.symm _)‖ = _
  rw [e.apply_symm_apply, Place.norm_algebraMap]

lemma split_of_padic (σ : F →+* ℚ_[p]) (hσ : ∀ x, ‖σ x‖ = v.toPlace.abv x) :
    v.Split := by
  let := normedAlgebraOfIsometry _ (v.toPlace.isometry_extend σ hσ)
  exact (mul_eq_one.mp ((absDegree_mul_finrank v.Comp ℚ_[p]).trans (absDegree_padic p))).1

lemma Split.restrict (i : F →+* K) {w : FinPlace K} (h : w.Split) :
    (w.restrict i).Split := by
  obtain ⟨σ, hσ⟩ := h.exists_padic rfl
  exact split_of_padic (σ.comp i) (fun x ↦ by rw [RingHom.comp_apply, abv_restrict, hσ])

lemma Split.labelFiber_eq [Field A] [CharZero A] [IsAlgClosed A]
    (h : v.Split) (hp : v.p.val = p)
    {P : A →+* QpBar p} {τ : F →+* A} (hτ : τ ∈ v.labelFiber P) :
    v.labelFiber P = {τ} := by
  obtain ⟨σ, e⟩ := Finset.card_eq_one.mp ((v.card_labelFiber P hp).trans h)
  rw [e, Finset.mem_singleton] at hτ
  rw [e, hτ]

lemma Split.emb_eq (h : v.Split) (hp : v.p.val = p) {σ τ : F →+* QpBar p}
    (hσ : ∀ x, ‖σ x‖ = v.toPlace.abv x) (hτ : ∀ x, ‖τ x‖ = v.toPlace.abv x) :
    σ = τ := by
  have hmem := (v.mem_labelFiber (RingHom.id _) σ).mpr hσ
  rwa [h.labelFiber_eq hp ((v.mem_labelFiber (RingHom.id _) τ).mpr hτ),
    Finset.mem_singleton] at hmem

end FinPlace

variable {q : Nat.Primes}

lemma completelySplit_iff :
    CompletelySplit F q ↔ ∀ v : FinPlace F, v.p = q → v.Split := by
  unfold CompletelySplit
  exact forall_congr' fun v ↦ forall_congr' fun h ↦ by rw [FinPlace.split_iff, h]

namespace CompletelySplit

lemma split (h : CompletelySplit F q) {v : FinPlace F} (hv : v.p = q) :
    v.Split :=
  completelySplit_iff.mp h v hv

lemma restrict (i : F →+* K) (h : CompletelySplit K q) :
    CompletelySplit F q := by
  refine completelySplit_iff.mpr fun v hv ↦ ?_
  obtain ⟨w, rfl⟩ := FinPlace.restrict_surjective i v
  exact (h.split ((w.p_restrict i).symm.trans hv)).restrict i

lemma embeds (h : CompletelySplit F q) :
    Nonempty (F →+* ℚ_[q.val]) := by
  obtain ⟨v, hv⟩ := FinPlace.p_surjective (K := F) q
  obtain ⟨σ, -⟩ := (h.split hv).exists_padic (congrArg Subtype.val hv)
  exact ⟨σ⟩

lemma iff_all_embed :
    CompletelySplit F q ↔
      ∀ σ : F →+* QpBar q.val, ∃ τ : F →+* ℚ_[q.val],
        (algebraMap ℚ_[q.val] (QpBar q.val)).comp τ = σ := by
  constructor
  · intro h σ
    obtain ⟨v, hv, hm⟩ := FinPlace.exists_mem_labelFiber (RingHom.id _) σ
    have hs := h.split (v := v) (Subtype.ext hv)
    obtain ⟨τ, ht⟩ := hs.exists_padic hv
    exact ⟨τ, hs.emb_eq hv (fun x ↦ by rw [RingHom.comp_apply, norm_algebraMap'', ht])
      ((v.mem_labelFiber (RingHom.id _) _).mp hm)⟩
  · intro h
    refine completelySplit_iff.mpr fun v hv ↦ ?_
    obtain ⟨σ, hm⟩ := v.labelFiber_nonempty (RingHom.id _) (congrArg Subtype.val hv)
    obtain ⟨τ, rfl⟩ := h σ
    apply FinPlace.split_of_padic τ
    intro x
    rw [← norm_algebraMap'' (L := QpBar q.val)]
    exact (v.mem_labelFiber _ _).mp hm x

end CompletelySplit

lemma exists_automorphism_comp [IsGalois ℚ F] [Field A] [CharZero A] (σ τ : F →+* A) :
    ∃ g : F ≃+* F, σ.comp g.toRingHom = τ := by
  let := σ.toAlgebra
  obtain ⟨g, he⟩ := (Normal.algHomEquivAut ℚ A F).symm.surjective τ.toRatAlgHom
  exact ⟨g.toRingEquiv, congrArg AlgHom.toRingHom he⟩

lemma completelySplit_iff_embeds [IsGalois ℚ F] :
    CompletelySplit F q ↔ Nonempty (F →+* ℚ_[q.val]) := by
  refine ⟨CompletelySplit.embeds, ?_⟩
  rintro ⟨τ⟩
  refine CompletelySplit.iff_all_embed.mpr fun σ ↦ ?_
  obtain ⟨g, hg⟩ := exists_automorphism_comp ((algebraMap _ _).comp τ) σ
  exact ⟨τ.comp g.toRingHom, hg⟩

end OAI.NumberTheory.Langlands
