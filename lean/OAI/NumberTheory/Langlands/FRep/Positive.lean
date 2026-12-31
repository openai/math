module

public import OAI.NumberTheory.Langlands.FRep.HT

/-! Number of positive Hodge–Tate labels -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {F : Type} [Field F] [NumberField F]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Number of positive Hodge–Tate labels, global. -/
def posHT (X : FRep (QpBar p) (AbsGal F)) : ℕ :=
  ∑ τ, (X.ht τ).countP (· > 0)

/-- Number of positive Hodge–Tate labels, local. -/
def localPosHT (X : FRep (QpBar p) (AbsGal K)) : ℕ :=
  ∑ᶠ τ, (X.localHT τ).countP (· > 0)

theorem localPosHT_eq [Fintype (PEmbedding p K)] (X : FRep (QpBar p) (AbsGal K)) :
    X.localPosHT = ∑ τ, (X.localHT τ).countP (· > 0) :=
  finsum_eq_sum_of_fintype _

theorem localPosHT_away (X : FRep (QpBar p) (AbsGal K)) (h : (resChar K).val ≠ p) :
    X.localPosHT = 0 := by
  have : IsEmpty (PEmbedding p K) := ⟨fun τ => h τ.resChar_eq⟩
  let := Fintype.ofFinite (PEmbedding p K)
  rw [localPosHT_eq X, Finset.univ_eq_empty, Finset.sum_empty]

theorem posHT_eq (X : FRep (QpBar p) (AbsGal F)) (S : Finset (FinPlace F))
    (hS : ∀ v : FinPlace F, (resChar v.Comp).val = p → v ∈ S) :
    X.posHT = ∑ v ∈ S, (X.loc v).localPosHT := by
  let (v : FinPlace F) : Fintype (PEmbedding p v.Comp) :=
    Fintype.ofInjective (fun τ => pEmbeddingRes ⟨v, τ⟩) fun _ _ h =>
      eq_of_heq (Sigma.mk.inj (pEmbeddingRes_injective h)).2
  simp only [posHT, localPosHT_eq (K := FinPlace.Comp _)]
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_of_injOn pEmbeddingRes pEmbeddingRes_injective.injOn
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro τ _ h
    rw [ht, Function.extend_apply']
    · exact Multiset.countP_zero _
    · rintro ⟨⟨v,σ⟩, hv⟩
      exact h ⟨⟨v,σ⟩, Finset.mem_sigma.mpr ⟨hS v σ.resChar_eq, Finset.mem_univ _⟩, hv⟩
  · rintro ⟨v,σ⟩ _
    rw [pEmbeddingRes, ht_local]
