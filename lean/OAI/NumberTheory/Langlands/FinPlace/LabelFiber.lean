module

public import OAI.NumberTheory.Langlands.Slope
public import OAI.ArithmeticGeometry.Langlands.PEmbeddingAlg
public import OAI.ArithmeticGeometry.Langlands.PEmbedding
public import OAI.NumberTheory.Langlands.Embedding
public import OAI.NumberTheory.Langlands.PlacesRestrict
import OAI.NumberTheory.Langlands.LocalClosureEmbeddings

/-!
# The fiber of embeddings at a place

Parametrize the embeddings selecting the place via a p-adic embedding of the coefficient field.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FinPlace

open ArithmeticGeometry.Langlands

attribute [local instance] PEmbedding.fintype

open scoped BigOperators

variable {F K A : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable [Field A] [CharZero A]

section

variable {R : Type} [NormedField R] {P : A →+* R}

lemma eq_of_mem_labelFiber {v w : FinPlace F} {τ : F →+* A}
    (hv : τ ∈ v.labelFiber P) (hw : τ ∈ w.labelFiber P) :
    v = w := by
  rw [mem_labelFiber] at hv hw
  exact Place.finite.inj (Place.ext (fun x ↦ (hv x).symm.trans (hw x)))

lemma comp_mem_labelFiber (i : F →+* K) {w : FinPlace K} {τ : K →+* A}
    (h : τ ∈ w.labelFiber P) :
    τ.comp i ∈ (w.restrict i).labelFiber P := by
  rw [mem_labelFiber] at h ⊢
  intro x
  rw [RingHom.comp_apply, abv_restrict, h]

end

variable {p : ℕ} [Fact p.Prime] (v : FinPlace F) (P : A →+* QpBar p)

lemma exists_mem_labelFiber (τ : F →+* A) :
    ∃ v : FinPlace F, v.p.val = p ∧ τ ∈ v.labelFiber P := by
  obtain ⟨v, h, g, hg, e⟩ := exists_extend_bar (P.comp τ)
  rw [resChar_padic] at h
  refine ⟨v, congrArg Subtype.val h, (mem_labelFiber ..).mpr fun x ↦ ?_⟩
  rw [← RingHom.comp_apply, ← e, hg.norm_map_of_map_zero (map_zero _), Place.norm_algebraMap]

variable [IsAlgClosed A]

private def restrictLabel (τ : PEmbedding p v.Comp) : v.labelFiber P :=
  ⟨(embComp F P).symm (pEmbeddingRes ⟨v, τ⟩), (mem_labelFiber ..).mpr fun x ↦ by
    rw [comp_embComp_symm_apply, norm_pEmbeddingRes]⟩

private lemma restrictLabel_bijective : Function.Bijective (v.restrictLabel P) := by
  constructor
  · intro τ σ e
    have h := congrArg Subtype.val e
    have e' : pEmbeddingRes ⟨v, τ⟩ = pEmbeddingRes ⟨v, σ⟩ := (embComp F P).symm.injective h
    exact eq_of_heq (Sigma.mk.inj (pEmbeddingRes_injective e')).2
  · rintro ⟨τ, h⟩
    obtain ⟨g, hg, e⟩ := v.toPlace.exists_extend_bar (P.comp τ) ((mem_labelFiber ..).mp h)
    exact ⟨⟨g, hg⟩, Subtype.ext ((embComp F P).symm_apply_eq.mpr (RingHom.ext e))⟩

/-- Parametrize the label fiber by embeddings of the completion. -/
def labelFiberEquiv : PEmbedding p v.Comp ≃ v.labelFiber P :=
  Equiv.ofBijective _ (v.restrictLabel_bijective P)

lemma map_labelFiberEquiv (τ : PEmbedding p v.Comp) (x) :
    P ((v.labelFiberEquiv P τ).val x) = τ.1 (algebraMap F _ x) :=
  comp_embComp_symm_apply F P (pEmbeddingRes ⟨v, τ⟩) x

lemma labelFiberEquiv_id (τ : PEmbedding p v.Comp) :
    (v.labelFiberEquiv (RingHom.id _) τ).val = pEmbeddingRes ⟨v, τ⟩ :=
  RingHom.ext (map_labelFiberEquiv v (RingHom.id _) τ)

lemma card_labelFiber (hp : v.p.val = p) :
    (v.labelFiber P).card = absDegree v.Comp := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr (v.labelFiberEquiv P),
    card_pEmbedding ((congrArg Subtype.val v.resChar_comp).trans hp)]

lemma labelFiber_nonempty (hp : v.p.val = p) :
    (v.labelFiber P).Nonempty := by
  rw [← Finset.card_pos, card_labelFiber _ _ hp]
  exact absDegree_pos _

lemma expect_labelFiber (f : (F →+* A) → ℝ) :
    𝔼 τ ∈ v.labelFiber P, f τ =
      𝔼 σ, f (v.labelFiberEquiv P σ).val := by
  rw [← Fintype.expect_equiv (v.labelFiberEquiv P).symm (fun τ ↦ f τ.val) _
    (fun τ ↦ by rw [Equiv.apply_symm_apply])]
  simp [Finset.expect, Finset.sum_attach]

lemma expect_labelFiber_comp_restrict (i : F →+* K)
    (w : FinPlace K) (hw : w.restrict i = v) (f : (F →+* A) → ℝ) :
    𝔼 τ ∈ w.labelFiber P, f (τ.comp i) = 𝔼 σ ∈ v.labelFiber P, f σ := by
  have e : w.toPlace.restrict i = v.toPlace := congrArg Place.finite hw
  rw [expect_labelFiber, expect_labelFiber, ← PEmbedding.expect_restrict
    _ (Place.isometry_map i e) (fun σ ↦ f (v.labelFiberEquiv P σ).val)]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f (RingHom.ext fun x ↦ ?_))
  apply P.injective
  rw [RingHom.comp_apply, map_labelFiberEquiv, map_labelFiberEquiv,
    PEmbedding.comp_apply, Place.map_algebraMap]

end OAI.NumberTheory.Langlands.FinPlace
