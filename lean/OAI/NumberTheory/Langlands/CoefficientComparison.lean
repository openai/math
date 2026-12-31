module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Comparison isomorphisms for coefficient fields

Two uncountable algebraically closed fields of the same cardinality are isomorphic
over a countable field. In particular, `exists_padic_complex_comparison` gives
comparison isomorphisms with prescribed restrictions for reciprocity.
-/

public section

namespace OAI.NumberTheory.Langlands

open Cardinal

variable {R K L : Type} [CommRing R] [Nontrivial R] [Countable R]
variable [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]

-- Relative version of Mathlib.FieldTheory.IsAlgClosed.Classification,
-- keeping track of the action on the countable base.
private theorem nonempty_algEquiv [Algebra R K] [Algebra R L]
    [FaithfulSMul R K] [FaithfulSMul R L] (hK : ℵ₀ < #K) (h : #K = #L) :
    Nonempty (K ≃ₐ[R] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have hst : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
      hs mk_le_aleph0 hK, h]
    exact IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
      ht mk_le_aleph0 (hK.trans_eq h)
  obtain ⟨e⟩ := Cardinal.eq.mp hst
  let S := Algebra.adjoin R (Set.range ((↑) : s → K))
  let T := Algebra.adjoin R (Set.range ((↑) : t → L))
  let f : S ≃ₐ[R] T := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  let : IsAlgClosure S K := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let : IsAlgClosure T L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨{ IsAlgClosure.equivOfEquiv K L f.toRingEquiv with commutes' := ?_ }⟩
  intro r
  change IsAlgClosure.equivOfEquiv K L f.toRingEquiv
    (algebraMap S K (algebraMap R S r)) = _
  rw [IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.coe_ringEquiv, f.commutes]
  rfl

theorem exists_countable_comparison_injective (σ : R →+* K) (τ : R →+* L)
    (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (hK : ℵ₀ < #K) (h : #K = #L) :
    ∃ ι : K ≃+* L, ∀ x, ι (σ x) = τ x := by
  let := σ.toAlgebra
  let := τ.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hσ
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hτ
  obtain ⟨e⟩ := nonempty_algEquiv (R := R) hK h
  exact ⟨e.toRingEquiv, e.commutes⟩

variable {E : Type} [Field E] [Countable E]

theorem exists_countable_comparison (σ : E →+* K) (τ : E →+* L)
    (hK : ℵ₀ < #K) (h : #K = #L) :
    ∃ ι : K ≃+* L, ∀ x, ι (σ x) = τ x :=
  exists_countable_comparison_injective σ τ σ.injective τ.injective hK h

variable (p : ℕ) [Fact p.Prime]

theorem mk_padic : #ℚ_[p] = 𝔠 := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField _)
  have : TopologicalSpace.SeparableSpace ℚ_[p] :=
    ⟨_, Set.countable_range _, Padic.denseRange_ratCast p⟩
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := ℚ_[p])
  apply (mk_le_of_injective hf.injective).trans
  rw [mk_arrow]
  simp [unitInterval, mk_Icc_real zero_lt_one]

theorem mk_padic_algClosure : #(AlgClosure ℚ_[p]) = 𝔠 := by
  refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans ?_) ?_
  · rw [mk_padic]
    exact max_le le_rfl aleph0_lt_continuum.le
  · rw [← mk_padic p]
    exact mk_le_of_injective (algebraMap ℚ_[p] _).injective

variable {p} in
theorem exists_padic_complex_comparison (σ : E →+* AlgClosure ℚ_[p]) (τ : E →+* ℂ) :
    ∃ ι : AlgClosure ℚ_[p] ≃+* ℂ, ∀ x, ι (σ x) = τ x :=
  exists_countable_comparison σ τ (by rw [mk_padic_algClosure]; exact aleph0_lt_continuum)
    ((mk_padic_algClosure p).trans mk_complex.symm)

theorem exists_padic_complex_equiv : Nonempty (AlgClosure ℚ_[p] ≃+* ℂ) := by
  obtain ⟨ι, _⟩ := exists_padic_complex_comparison (algebraMap ℚ (AlgClosure ℚ_[p]))
    (algebraMap ℚ ℂ)
  exact ⟨ι⟩

end OAI.NumberTheory.Langlands
