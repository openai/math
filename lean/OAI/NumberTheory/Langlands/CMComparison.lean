module

public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.MaximalCM
import OAI.NumberTheory.Langlands.Embedding
import OAI.NumberTheory.Langlands.CMOrbit
import OAI.NumberTheory.Langlands.PComparison
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.FieldTheory.Langlands.Fixed

/-!
# CM automorphisms on p-adic coefficient fields
-/

public section

namespace OAI.NumberTheory.Langlands

open FieldTheory.Langlands

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime]


lemma exists_fixedCM_padic (σ τ : F →+* QpBar p)
    (h : ∀ x ∈ maximalCM F, σ x = τ x) :
    ∃ g : QpBar p ≃+* QpBar p,
      (∀ x ∈ maximalCM (QpBar p), g x = x) ∧ ∀ x, g (σ x) = τ x := by
  let i : AlgClosure ℚ →+* QpBar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨σ', rfl⟩ := (embComp_bijective F i).2 σ
  obtain ⟨τ', rfl⟩ := (embComp_bijective F i).2 τ
  obtain ⟨g, hg, hστ⟩ := exists_fixedCM_comp σ' τ' (fun x hx ↦ i.injective (h x hx))
  have := countable_of_isAlgebraic ℚ (AlgClosure ℚ)
  obtain ⟨e, he⟩ := exists_padic_comparison i (i.comp g.toRingEquiv.toRingHom)
  refine ⟨e, ?_, fun x ↦ (he _).trans (congrArg i (hστ x))⟩
  obtain ⟨j⟩ := exists_padic_complex_equiv p
  have : Nonempty (QpBar p →+* ℂ) := ⟨j⟩
  intro x hx
  obtain ⟨y, rfl⟩ : x ∈ Set.range i := by
    obtain ⟨f, hf⟩ := (embComp_bijective (maximalCM (QpBar p)) i).2
      (maximalCM (QpBar p)).val.toRingHom
    exact ⟨_, DFunLike.congr_fun hf ⟨x, hx⟩⟩
  exact (he y).trans (congrArg i (hg y ((map_mem_maximalCM_iff i).mp hx)))

end OAI.NumberTheory.Langlands
