module

public import OAI.ArithmeticGeometry.Langlands.PEmbedding
import OAI.NumberTheory.Langlands.LocalClosureEmbeddings

/-!
# Extension of p-adic embeddings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands


variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

lemma pEmbeddingRes_surjective : Function.Surjective (pEmbeddingRes (F := F) (p := p)) := by
  intro σ
  obtain ⟨v, _, τ, hτ, h⟩ := FinPlace.exists_extend_bar σ
  exact ⟨⟨v, τ, hτ⟩, RingHom.ext h⟩

def pEmbeddingResEquiv : (Σ v : FinPlace F, PEmbedding p v.Comp) ≃ (F →+* QpBar p) :=
  Equiv.ofBijective pEmbeddingRes ⟨pEmbeddingRes_injective, pEmbeddingRes_surjective⟩

@[elab_as_elim]
lemma pEmbedding_induction {P : (F →+* QpBar p) → Prop} (σ)
    (localize : ∀ (v : FinPlace F) (τ : PEmbedding p v.Comp),
      P (τ.1.comp (algebraMap F _))) : P σ := by
  obtain ⟨⟨v, τ⟩, rfl⟩ := pEmbeddingRes_surjective σ
  exact localize v τ


namespace PEmbedding

open Analysis.Langlands

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]

/-- Composition of a label with a local embedding. -/
def comp (τ : PEmbedding p L) (f : K →+* L) (hf : Isometry f) : PEmbedding p K :=
  ⟨τ.1.comp f, τ.2.comp hf⟩

/-- Composition on the left by a coefficient automorphism. -/
def map (σ : Gp p) (τ : PEmbedding p K) : PEmbedding p K :=
  ⟨σ.toRingHom.comp τ.1, (isometry_of_isAlgebraic σ.toAlgHom).comp τ.2⟩

variable [LocalFld K] [IsUltrametricDist K]

theorem nonempty_iff : Nonempty (PEmbedding p K) ↔ (resChar K).val = p := by
  refine ⟨fun ⟨τ⟩ => τ.resChar_eq, fun h => ?_⟩
  let := normedAlgebraOfIsometry _ (isometry_pClosure K p h)
  have := LocalFld.finiteDimensional ℚ_[p] K
  let f : K →ₐ[ℚ_[p]] QpBar p := IsAlgClosed.lift
  exact ⟨f.toRingHom, isometry_of_isAlgebraic f⟩

omit [IsUltrametricDist K] in
theorem surjective_comp [LocalFld L] (f : K →+* L) (hf : Isometry f) :
    Function.Surjective (fun τ : PEmbedding p L => τ.comp f hf) := by
  intro s
  let := normedAlgebraOfIsometry f hf
  let := normedAlgebraOfIsometry s.1 s.2
  have := LocalFld.finiteDimensional K L
  let τ : L →ₐ[K] QpBar p := IsAlgClosed.lift
  exact ⟨⟨τ.toRingHom, isometry_of_isAlgebraic τ⟩, Subtype.ext (RingHom.ext τ.commutes)⟩

omit [IsUltrametricDist K] in
/-- Labels as `ℚ_[p]`-algebra embeddings, when there is a chosen embedding of the base. -/
def algHomEquiv [NormedAlgebra ℚ_[p] K] :
    PEmbedding p K ≃ (K →ₐ[ℚ_[p]] QpBar p) where
  toFun τ := {
    τ.1 with
    commutes' := DFunLike.congr_fun (ringHom_eq_of_rat_dense (Padic.denseRange_ratCast p)
      (τ.1.comp (algebraMap _ _)) _ (τ.2.continuous.comp (isometry_algebraMap _ _).continuous)
      (isometry_algebraMap _ _).continuous)
  }
  invFun τ :=
    haveI := LocalFld.finiteDimensional ℚ_[p] K
    ⟨τ.toRingHom, isometry_of_isAlgebraic τ⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (PEmbedding p K) := by
  cases isEmpty_or_nonempty (PEmbedding p K)
  · infer_instance
  · let := normedAlgebraOfIsometry _ (isometry_pClosure K p (nonempty_iff.mp ‹_›))
    have := LocalFld.finiteDimensional ℚ_[p] K
    exact Finite.of_equiv _ algHomEquiv.symm

theorem exists_map_eq (τ υ : PEmbedding p K) : ∃ σ : Gp p, τ.map σ = υ := by
  let := normedAlgebraOfIsometry _ (isometry_pClosure K p τ.resChar_eq)
  have := LocalFld.finiteDimensional ℚ_[p] K
  let := τ.1.toAlgebra
  have : IsScalarTower ℚ_[p] K (QpBar p) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((algHomEquiv τ).commutes x).symm)
  exact ⟨AlgEquiv.ofBijective ((algHomEquiv υ).liftNormal _)
    (AlgHom.normal_bijective _ _ _ _),
    Subtype.ext (RingHom.ext ((algHomEquiv υ).liftNormal_commutes _))⟩

end PEmbedding

end OAI.ArithmeticGeometry.Langlands
