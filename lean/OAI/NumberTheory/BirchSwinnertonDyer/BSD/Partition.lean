module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Embeddings from completions

Fix a place `v` of `K`. We analyze embeddings `L →ₐ[K] AlgebraicClosure K`
giving a fixed `w` over `v`. Through `v.prolong`, these correspond exactly to
`w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion`. Thus the fiber
has cardinality the relative local degree, and the decomposition group acts
transitively on it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

section Lemmas
lemma exists_embedding_factor {F L A C : Type*} [Field F] [Field L] [Field A] [Field C]
    [Algebra F L] [Algebra F A] [Algebra F C]
    [Algebra.IsAlgebraic F L] [IsAlgClosed A]
    (i : L →ₐ[F] C) (j : A →ₐ[F] C) :
    ∃ k : L →ₐ[F] A, ∀ x, j (k x) = i x := by
  let i' : L →ₐ[F] j.fieldRange :=
    i.codRestrict j.fieldRange.toSubalgebra (fun x => mem_range_of_isIntegral j
      ((Algebra.IsIntegral.isIntegral x).map i))
  exact ⟨j.equivFieldRange.symm.toAlgHom.comp i', fun x =>
    congrArg Subtype.val (j.equivFieldRange.apply_symm_apply (i' x))⟩

open UniformSpace

variable {K L F E A : Type*} [Field K] [Field L] [Algebra K L]
  [NormedField F] [NormedField E] [NormedField A] [Algebra K F]
  [NormedAlgebra F E] [NormedAlgebra F A] [IsAlgClosed A] [Algebra.IsAlgebraic F E]

lemma exists_extend_alg
    (hd : DenseRange (algebraMap K F)) (i : L →+* E) (hi : DenseRange i)
    (j : L →+* A) (hn : ∀ x, ‖j x‖ = ‖i x‖)
    (hci : ∀ x, i (algebraMap K L x) = algebraMap F E (algebraMap K F x))
    (hcj : ∀ x, j (algebraMap K L x) = algebraMap F A (algebraMap K F x)) :
    ∃ f : E →ₐ[F] A, ∀ x, f (i x) = j x := by
  let a : A →ₐ[F] Completion A :=
    { Completion.coeRingHom with commutes' := fun _ => rfl }
  obtain ⟨g,hg,h⟩ := exists_extend_norm i hi (a.toRingHom.comp j)
    (fun x => (Completion.norm_coe _).trans (hn x))
  have hcomm : g ∘ algebraMap F E = algebraMap F (Completion A) := by
    refine hd.equalizer
      ((AddMonoidHomClass.isometry_of_norm g hg).continuous.comp (continuous_algebraMap _ _))
      (continuous_algebraMap _ _) (funext fun x => ?_)
    simp only [Function.comp_apply]
    rw [← hci, h, RingHom.comp_apply, hcj]
    exact a.commutes _
  let g' : E →ₐ[F] Completion A := { g with commutes' := congrFun hcomm }
  obtain ⟨f,hf⟩ := exists_embedding_factor g' a
  exact ⟨f,fun x => a.injective ((hf _).trans (h x))⟩

end Lemmas

open scoped LocalNorm PlaceNorm

variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

namespace Place

variable (v : Place K)

lemma mem_decomp_iff {σ : GalAbs K} :
    σ ∈ v.decomp ↔ ∀ x, v.absClosure (σ x) = v.absClosure x := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact v.absClosure_loc σ
  · intro h
    let j := v.prolong.comp σ.toAlgHom
    have comm (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion) (x) :
        i.toRingHom (algebraMap K _ x) =
          algebraMap v.Completion _ (algebraMap K v.Completion x) :=
      (i.commutes x).trans (IsScalarTower.algebraMap_apply K v.Completion _ x)
    obtain ⟨f,hf⟩ := exists_extend_alg v.dense v.prolong.toRingHom v.denseRange_prolong
      j.toRingHom h (comm _) (comm _)
    let τ : GalAbs v.Completion :=
      AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ f)
    refine ⟨τ, AlgEquiv.ext fun x => v.prolong.injective ?_⟩
    exact (v.loc_apply τ x).trans (hf x)

namespace IsCompletionTower

variable {v} {w : Place L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h

lemma exists_embeddingEquiv :
    ∃ e : {i : L →ₐ[K] AlgebraicClosure K // v.over i = w} ≃
        (w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion),
      ∀ i x, e i (algebraMap L _ x) = v.prolong (i.val x) := by
  have := h.finiteDimensional
  let A := {i : L →ₐ[K] AlgebraicClosure K // v.over i = w}
  let B := w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion
  have forward (i : A) : ∃ j : B, ∀ x, j (algebraMap L _ x) = v.prolong (i.val x) := by
    let j := v.prolong.comp i.val
    exact exists_extend_alg v.dense (algebraMap L w.Completion) w.dense j.toRingHom
      (fun x => (v.abs_over i.val x).symm.trans (by rw [i.property, abs_apply]))
      (fun x => (h.comm x).symm)
      (fun x => (j.commutes x).trans (IsScalarTower.algebraMap_apply K v.Completion _ x))
  have reverse (j : B) : ∃ i : A, ∀ x, j (algebraMap L _ x) = v.prolong (i.val x) := by
    let j' : L →ₐ[K] AlgebraicClosure v.Completion :=
      { j.toRingHom.comp (algebraMap L _) with
        commutes' := fun x => by
          change j (algebraMap L _ (algebraMap K L x)) = _
          rw [← h.comm, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
    obtain ⟨i,hi⟩ := exists_embedding_factor j' v.prolong
    have : v.over i = w := by
      apply ext_abs
      intro x
      rw [abs_over, absClosure_apply, hi, abs_apply]
      exact norm_algHom j _
    exact ⟨⟨i,this⟩, fun x => (hi x).symm⟩
  choose f hf using forward
  choose g hg using reverse
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · intro i
    exact Subtype.ext (AlgHom.ext fun x => v.prolong.injective
      ((hg (f i) x).symm.trans (hf i x)))
  · intro j
    have hc (k : B) : Continuous k :=
      (AddMonoidHomClass.isometry_of_norm k (norm_algHom k)).continuous
    exact DFunLike.coe_injective (w.dense.equalizer (hc _) (hc _)
      (funext fun x => (hf (g j) x).trans (hg j x).symm))

/-- Embeddings at `w` correspond to embeddings of the completion. -/
def embeddingEquiv :
    {i : L →ₐ[K] AlgebraicClosure K // v.over i = w} ≃
      (w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion) :=
  h.exists_embeddingEquiv.choose

lemma embeddingEquiv_algebraMap (i) (x) :
    h.embeddingEquiv i (algebraMap L _ x) = v.prolong (i.val x) :=
  h.exists_embeddingEquiv.choose_spec i x

lemma exists_embedding_of_over (i : L →ₐ[K] AlgebraicClosure K) (hi : v.over i = w) :
    ∃ j : w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion,
      ∀ x, j (algebraMap L _ x) = v.prolong (i x) :=
  ⟨_,h.embeddingEquiv_algebraMap ⟨i,hi⟩⟩

end IsCompletionTower

lemma exists_over {w : Place L} (h : w.below K = v) :
    ∃ i : L →ₐ[K] AlgebraicClosure K, v.over i = w := by
  let := w.completionAlg h
  have hc := w.isCompletionTower h
  have := hc.finiteDimensional
  let i := hc.embeddingEquiv.symm IsAlgClosed.lift
  exact ⟨i.val,i.property⟩

lemma card_fiber_over {w : Place L} (h : w.below K = v) :
    Nat.card {i : L →ₐ[K] AlgebraicClosure K // v.over i = w} = w.relDegree K := by
  let := w.completionAlg h
  have hc := w.isCompletionTower h
  have := hc.finiteDimensional
  rw [Nat.card_congr hc.embeddingEquiv, Nat.card_eq_fintype_card, AlgHom.card, hc.finrank]

lemma over_eq_iff {i j : L →ₐ[K] AlgebraicClosure K} :
    v.over i = v.over j ↔ ∃ σ ∈ v.decomp, ∀ x, σ (i x) = j x := by
  constructor
  · intro h
    let := (v.over j).completionAlg (v.below_over j)
    have hc := (v.over j).isCompletionTower (v.below_over j)
    obtain ⟨i',hi⟩ := hc.exists_embedding_of_over i h
    obtain ⟨j',hj⟩ := hc.exists_embedding_of_over j rfl
    obtain ⟨σ,hσ⟩ := exists_gal_postcomp i' j'
    refine ⟨v.loc σ, ⟨_,rfl⟩, fun x => embedding_injective v.prolong ?_⟩
    rw [loc_apply, ← hi, hσ, hj]
  · rintro ⟨σ,hσ,h⟩
    apply ext_abs
    intro x
    rw [abs_over, abs_over, ← h, (v.mem_decomp_iff.mp hσ)]

lemma over_gal (i : L →ₐ[K] AlgebraicClosure K) {σ : GalAbs K} (hσ : σ ∈ v.decomp) :
    v.over (σ.toAlgHom.comp i) = v.over i :=
  (v.over_eq_iff.mpr ⟨σ,hσ,fun _ => rfl⟩).symm

end Place

namespace FPlace
variable (v : FPlace K)

lemma mem_decomp_iff {σ : GalAbs K} :
    σ ∈ v.decomp ↔ ∀ x, v.absClosure (σ x) = v.absClosure x :=
  (Place.finite v).mem_decomp_iff

lemma exists_over {w : FPlace L} (h : w.below K = v) :
    ∃ i : L →ₐ[K] AlgebraicClosure K, v.over i = w := by
  obtain ⟨i,hi⟩ := (Place.finite v).exists_over (w := .finite w) (congrArg Place.finite h)
  exact ⟨i, Place.finite.inj hi⟩

lemma over_eq_iff {i j : L →ₐ[K] AlgebraicClosure K} :
    v.over i = v.over j ↔ ∃ σ ∈ v.decomp, ∀ x, σ (i x) = j x :=
  Iff.trans (by rw [place_over, place_over, Place.finite.injEq])
    (Place.finite v).over_eq_iff

lemma over_gal (i : L →ₐ[K] AlgebraicClosure K) {σ : GalAbs K} (hσ : σ ∈ v.decomp) :
    v.over (σ.toAlgHom.comp i) = v.over i :=
  Place.finite.inj ((Place.finite v).over_gal i hσ)

lemma card_fiber_over {w : FPlace L} (h : w.below K = v) :
    Nat.card {i : L →ₐ[K] AlgebraicClosure K // v.over i = w} = w.relDegree K := by
  have e := (Place.finite v).card_fiber_over (w := .finite w) (congrArg Place.finite h)
  simp only [place_over, Place.finite.injEq] at e
  exact e

end FPlace

namespace IPlace
variable (v : IPlace K)

lemma mem_decomp_iff {σ : GalAbs K} :
    σ ∈ v.decomp ↔ ∀ x, v.absClosure (σ x) = v.absClosure x :=
  (Place.infinite v).mem_decomp_iff

lemma exists_over {w : IPlace L} (h : w.below K = v) :
    ∃ i : L →ₐ[K] AlgebraicClosure K, v.over i = w := by
  obtain ⟨i,hi⟩ := (Place.infinite v).exists_over (w := .infinite w) (congrArg Place.infinite h)
  exact ⟨i, Place.infinite.inj hi⟩

lemma over_eq_iff {i j : L →ₐ[K] AlgebraicClosure K} :
    v.over i = v.over j ↔ ∃ σ ∈ v.decomp, ∀ x, σ (i x) = j x :=
  Iff.trans (by rw [place_over, place_over, Place.infinite.injEq])
    (Place.infinite v).over_eq_iff

lemma over_gal (i : L →ₐ[K] AlgebraicClosure K) {σ : GalAbs K} (hσ : σ ∈ v.decomp) :
    v.over (σ.toAlgHom.comp i) = v.over i :=
  Place.infinite.inj ((Place.infinite v).over_gal i hσ)

lemma card_fiber_over {w : IPlace L} (h : w.below K = v) :
    Nat.card {i : L →ₐ[K] AlgebraicClosure K // v.over i = w} = w.relDegree K := by
  have e := (Place.infinite v).card_fiber_over (w := .infinite w) (congrArg Place.infinite h)
  simp only [place_over, Place.infinite.injEq] at e
  exact e

end IPlace

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
