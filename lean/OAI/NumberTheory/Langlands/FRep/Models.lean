module

public import OAI.NumberTheory.Langlands.CompanionsDefs
public import OAI.NumberTheory.Langlands.FRepMatrix

/-!
# Matrix models of companions

Definition for P8, thm:companions-models. A homomorphism to
matrices over the completed coefficient field, with integral entries (hence also
integral inverse matrix: apply to the inverse in the group). It realizes all
companions over all embeddings extending to this completion.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

open _root_.NumberField

variable [PeriodRings] {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F)) (j : AlgClosure ℚ →+* QpBar p)

/-- A matrix model of X compatible at embeddings of K, the target field of the model.
For example K can be a completion at a finite place of E. -/
structure MatrixModel (E : IntermediateField ℚ (AlgClosure ℚ)) {K : Type} [NormedField K]
    (σ : E →+* K) where
  matrices : AbsGal F →* Matrix (Fin X.dim) (Fin X.dim) K
  integral : ∀ g i k, ‖matrices g i k‖ ≤ 1
  continuous : Continuous matrices
  compatible {q : ℕ} [Fact q.Prime] (τ : K →+* QpBar q) (hτ : Continuous τ)
    (j' : AlgClosure ℚ →+* QpBar q) (hj : ∀ x : E, τ (σ x) = j' x) :
    X.Companions j (.ofMatrix (τ.mapMatrix.toMonoidHom.comp matrices)) j'

/-- Model at each finite place of E. -/
abbrev ModelFamily (E : IntermediateField ℚ (AlgClosure ℚ)) [NumberField E] :=
  ∀ v : FinPlace E, X.MatrixModel j E (algebraMap E v.Comp)

variable {X j} {E E' : IntermediateField ℚ (AlgClosure ℚ)}
  {K K' : Type} [NormedField K] [NormedField K'] {σ : E →+* K}

/-- Extend the matrix model, as in finite enlargement of E. -/
noncomputable def MatrixModel.map (M : X.MatrixModel j E σ) (he : E ≤ E')
    (σ' : E' →+* K') (f : K →+* K') (hf : Isometry f)
    (hext : ∀ x : E, f (σ x) = σ' ⟨x,he x.property⟩) :
    X.MatrixModel j E' σ' where
  matrices := f.mapMatrix.toMonoidHom.comp M.matrices
  integral g i k := (hf.norm_map_of_map_zero (map_zero f) (M.matrices g i k)).trans_le
    (M.integral g i k)
  continuous := by
    apply continuous_matrix
    intro i k
    exact hf.continuous.comp (M.continuous.matrix_elem i k)
  compatible τ hτ j' hj := M.compatible (τ.comp f) (hτ.comp hf.continuous) j' fun x =>
    (congrArg τ (hext x)).trans (hj ⟨x,he x.property⟩)

end OAI.NumberTheory.Langlands.FRep
