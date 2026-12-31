module

public import OAI.NumberTheory.Langlands.FRep.GeoLoc
public import OAI.ArithmeticGeometry.Langlands.PEmbedding
public import OAI.NumberTheory.Langlands.FRep.LocalHT

/-!
# Global Hodge–Tate labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable {F : Type} [Field F] [NumberField F] [PeriodRings] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))

/-- Hodge–Tate labels for a geometric representation at a p-adic embedding.
Convention: cyclotomic character has label +1. Defined by the local labels
at the induced place (see `ht_local`). Surjectivity of `pEmbeddingRes`
is proved separately, so the fallback case of `extend` never occurs. -/
def ht : (F →+* QpBar p) → Multiset ℤ :=
  Function.extend pEmbeddingRes (fun s => (X.loc s.1).localHT s.2) 0

lemma ht_local (v : FinPlace F) (τ : PEmbedding p v.Comp) :
    X.ht (τ.1.comp (algebraMap _ _)) = (X.loc v).localHT τ :=
  pEmbeddingRes_injective.extend_apply (fun s => (X.loc s.1).localHT s.2) 0 ⟨v, τ⟩

/-- Nonnegative labels at all embeddings (does not include geometricity). -/
def Effective : Prop := ∀ τ i, i ∈ X.ht τ → 0 ≤ i

/-- Labels in a closed interval at all embeddings. -/
def HTRange (a b : ℤ) : Prop := ∀ τ i, i ∈ X.ht τ → i ∈ Set.Icc a b

/-- Twice the mean of all labels (defined as zero in dimension zero).
The weight for arithmetic Frobenius; use its negative for geometric Frobenius. -/
def arithWeight : ℚ :=
  2 * (∑ τ, ((X.ht τ).sum : ℚ)) / ((Module.finrank ℚ F : ℚ) * X.dim)

end OAI.NumberTheory.Langlands.FRep
