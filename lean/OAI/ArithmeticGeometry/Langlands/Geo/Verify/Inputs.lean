module

public import OAI.ArithmeticGeometry.Langlands.Geo.Verify.Underlying
public import OAI.NumberTheory.Langlands.ClosureHom.LocalLabel
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.PeriodConstants

/-!
# Dictionary: local field and embedding inputs over p
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Geo.Verify

open Analysis.Langlands NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Every global embedding used for HT labels comes from a unique completion
and isometric embedding. In particular the `Function.extend` in `ht` is total. -/
theorem extensions (σ : F →+* QpBar p) :
    ∃! s : (Σ v : FinPlace F, PEmbedding p v.Comp),
      s.2.val.comp (algebraMap F s.1.Comp) = σ := by
  exact pEmbeddingResEquiv.bijective.existsUnique _

theorem primes (v : FinPlace F) :
    resChar v.Comp = v.p ∧ (Nonempty (PEmbedding p v.Comp) ↔ v.p.val = p) :=
  ⟨v.resChar_comp, by rw [PEmbedding.nonempty_iff, v.resChar_comp]⟩

theorem size (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] :
    Nat.card (F →+* QpBar p) = Module.finrank ℚ F ∧ 0 < Module.finrank ℚ F :=
  ⟨by rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card], Module.finrank_pos⟩

/-- The p-adic auxiliary choice exists. -/
theorem lift (h : (resChar K).val = p) : Isometry (pClosure K p h).base :=
  isometry_pClosure K p h

/-- Isometric embeddings range over the continuous ones when residue characteristic matches. -/
theorem continuous (h : (resChar K).val = p) (σ : K →+* QpBar p) :
    Continuous σ ↔ Isometry σ := by
  refine ⟨fun hc => ?_, (·.continuous)⟩
  let := normedAlgebraOfIsometry _ (lift h)
  have := LocalFld.finiteDimensional ℚ_[p] K
  let f : K →ₐ[ℚ_[p]] QpBar p := {
    σ with
    commutes' := DFunLike.congr_fun (ringHom_eq_of_rat_dense (Padic.denseRange_ratCast p)
      (σ.comp (algebraMap _ _)) _ (hc.comp (isometry_algebraMap _ _).continuous)
      (isometry_algebraMap _ _).continuous)
  }
  exact isometry_of_isAlgebraic f

variable (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base)

omit [IsUltrametricDist K] in
/-- This choice identifies algebraic closures, transporting the Galois action and K.
Embeddings for labels transport along this identification (precise direction). -/
theorem fixed :
    Function.Bijective c.bar ∧
    (∀ g x, c.bar ((c.galMap g) x) = g (c.bar x)) ∧
    (∀ x, c.bar (c.fixedBaseEquiv hc x) = algebraMap K _ x) ∧
    (∀ τ x, c.labelEquiv hc τ (c.fixedBaseEquiv hc x) = τ.val x) :=
  ⟨c.bijective_bar (c.finite_of_padic hc), c.bar_galMap,
    c.bar_emb (c.finite_of_padic hc), c.labelEquiv_fixedBaseEquiv hc⟩

omit [IsUltrametricDist K] in
/-- To compute this label with finite coefficients, these may
always be taken to contain the image of the label embedding (use `models`). -/
theorem large (τ : PEmbedding p K) :
    ∃ M : IntermediateField ℚ_[p] (QpBar p), FiniteDimensional ℚ_[p] M ∧
      ∀ E ≥ M, ∃ t : _ →ₐ[ℚ_[p]] E, E.val.comp t = c.labelEquiv hc τ := by
  have : FiniteDimensional ℚ_[p] (fixedBase c.galMap.toMonoidHom) :=
    fixedBase.finite (c.isOpen_range (c.finite_of_padic hc))
  let s := c.labelEquiv hc τ
  refine ⟨s.fieldRange, (AlgEquiv.ofInjectiveField s).toLinearEquiv.finiteDimensional,
    fun E h => ?_⟩
  exact ⟨s.codRestrict E.toSubalgebra (fun x => h ⟨x, rfl⟩), rfl⟩

end OAI.ArithmeticGeometry.Langlands.Geo.Verify
