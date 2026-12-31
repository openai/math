module

public import OAI.NumberTheory.Langlands.AG.Classifier
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.QC.Total

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable (k : Type) [Field k]

/-- Branch criterion from pointwise conditions, and geometry around an envelope. -/
class BranchGeometryAPI : Prop where
  criterion {Z X : Space k} {f : Z ⟶ X} :
    PerfectQP Z → PerfectQP X → UniversallyClosed f →
    IsOpen (Set.range (ptMap (Space.diagonal f))) → Branch f
  thickening {Z E X : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X} :
    IsEnvelope f i p → PerfectQP X →
    ∃ (W : Space k) (w : W ⟶ E) (V : QC X) (r : ℕ) (j : W ⟶ V.total),
      ClosedImm w ∧ FinitePresentation w ∧
      Set.range (ptMap w) = Set.range (ptMap i) ∧
      Branch (w ≫ p) ∧ FinitePresentation (w ≫ p) ∧
      V.HasRank r ∧ j ≫ V.totalProj = w ≫ p ∧ ClosedImm j ∧ FinitePresentation j
  charted {Z E X : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X} :
    IsClassifier f i p → PerfectQP X →
    Charted E ∧ ∃ (B : CommAlgCat.{0} k) (u : Spec B ⟶ E),
      PerfectQP (Spec B) ∧ Etale u ∧ Function.Surjective (ptMap u) ∧ Etale (u ≫ p)

alias Branch.of_criterion := BranchGeometryAPI.criterion
alias IsEnvelope.thickening := BranchGeometryAPI.thickening
alias IsClassifier.charted := BranchGeometryAPI.charted

end OAI.NumberTheory.Langlands.AG
