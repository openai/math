module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ExternalComparison
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Blocks
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast

/-! Snapshot kit. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix Nonstandard ComparisonFamily

private lemma unit : ∀ᵂ M, ∀ [TwoAdic M] [IndexWorld M]
    {K Pick : Type} [Field K] (σ : Pick → K →+* ★ℂ),
    fromPointComparison σ Unit (fun _ => ✧PointComparison.unit) = ComparisonFamily.unit _ := by
  eventually M =>
  intro _ _ K Pick _ σ
  apply ComparisonFamily.ext <;> funext <;>
    simp only [fromPointComparison, ComparisonFamily.unit, Diagram.ofIn, Pi.one_apply] <;>
    change _ = 1
  all_goals lin_transfer
  · rfl
  · exact PointComparison.H_unit
  · exact PointComparison.unit.flow_zero _ rfl
  · exact PointComparison.move_unit _

private lemma sums : ∀ᵂ M, ∀ [TwoAdic M] [IndexWorld M]
    {K Pick : Type} [Field K] (σ : Pick → K →+* ★ℂ)
    (i : Type) [DecidableEq i] [Fintype i] [FrameIx i]
    (j : Type) [DecidableEq j] [Fintype j] [FrameIx j]
    (X : Pick → internalDiagram i) (Y : Pick → internalDiagram j),
    fromPointComparison σ (i ⊕ j) (fun p => ✧((⬡(X p)).sum ⬡(Y p))) =
      (fromPointComparison σ i X).sum (fromPointComparison σ j Y) := by
  eventually M =>
  intro _ _ K Pick _ σ i _ _ _ j _ _ _ X Y
  apply ComparisonFamily.ext <;> funext <;>
    simp only [sum,fromPointComparison,Diagram.ofIn] <;>
    lin_transfer
  · rfl
  · exact PointComparison.H_sum ..
  · exact PointComparison.flow_sum ..
  · exact PointComparison.move_sum ..

private lemma witness : ∀ᵂ M, ∀ [TwoAdic M] [IndexWorld M]
    {K Pick : Type} [Field K] (σ : Pick → K →+* ★ℂ)
    (i : Type) [DecidableEq i] [Fintype i] [FrameIx i]
    (j : Type) [DecidableEq j] [Fintype j] [FrameIx j]
    (X : Pick → internalDiagram i) (Y : Pick → internalDiagram j)
    (f : Matrix j i K) (b : Matrix j i ℚ)
    (β : iMat ℚ j i),
    asMat ℚ j i β = b.map (Rat.castHom (★ℚ)) →
    (∀ p, ∃ A : iMat ℂ j i, f.map (σ p) = asMat ℂ j i A ∧
      ☆((⬡(X p)).Agree ⬡(Y p) β A)) →
    (fromPointComparison σ i X).Realizes (fromPointComparison σ j Y) f (fun _ => b)
      (b.map (Rat.castHom (★ℚ_[2]))) := by
  eventually M =>
  intro _ _ K Pick _ σ i _ _ _ j _ _ _ X Y f b β std h
  have r : b.map (Rat.castHom (★ℂ)) = (asMat ℚ j i β).map (algebraMap (★ℚ) (★ℂ)) := by
    rw [std]; exact Matrix.ext fun _ _ => (map_ratCast (algebraMap (★ℚ) (★ℂ)) _).symm
  have r' : b.map (Rat.castHom (★ℚ_[2])) = (asMat ℚ j i β).map
      (algebraMap (★ℚ) (★ℚ_[2])) := by
    rw [std]
    exact Matrix.ext fun _ _ => (map_ratCast (algebraMap (★ℚ) (★ℚ_[2])) _).symm
  constructor <;> intro p <;> obtain ⟨A,e,d⟩ := h p <;>
    simp only [fromPointComparison,Diagram.ofIn,e,r,r']
  all_goals lin_transfer [d]
  · exact fun h => h.P.symm
  · exact fun h => PointComparison.H_sq _ _ h.M
  · exact fun h τ => PointComparison.flow_sq _ _ h.N τ
  · exact fun h n => PointComparison.move_sq _ _ h.N h.tr.symm n

theorem localComparison : ∀ᵂ M, ∀ [TwoAdic M] [IndexWorld M]
    {K Pick : Type} [Field K] (σ : Pick → K →+* ★ℂ), LocalComparison σ := by
  eventually M =>
  intro _ _ K Pick _ σ
  refine ⟨‡unit σ, ‡sums σ, ?_, ?_, ?_, ?_, ‡witness σ⟩
  · intro i _ _ _ j _ _ _ X Y
    apply ComparisonFamily.ext <;> funext <;>
      simp only [tensor,fromPointComparison,Diagram.ofIn] <;> lin_transfer
    · rfl
    · exact PointComparison.H_tensor ..
    · exact PointComparison.flow_tensor ..
    · exact PointComparison.move_tensor ..
  · intro i _ _ _ X
    apply ComparisonFamily.ext <;> funext <;>
      simp only [dual,fromPointComparison,Diagram.ofIn] <;> lin_transfer
    · rfl
    · exact PointComparison.H_dual ..
    · exact PointComparison.flow_dual ..
    · exact PointComparison.move_dual ..
  · intro i _ _ _ X h
    constructor
    · intro p τ
      simp only [fromPointComparison,Diagram.ofIn]
      change _ = 1
      lin_transfer [h p]
      exact fun h => PointComparison.flow_zero _ _ h
    · intro p n m
      simp only [fromPointComparison,Diagram.ofIn]
      lin_transfer [h p]
      intro h
      unfold PointComparison.move
      rw [PointComparison.flow_zero _ _ h, PointComparison.flow_zero _ _ h]
  · intro i _ _ _ _ X
    apply ComparisonFamily.ext <;> funext <;>
      simp only [ComparisonFamily.reindex,fromPointComparison,Diagram.ofIn] <;>
      lin_transfer <;> rfl

end OAI.AlgebraicGeometry.ZilberPink.Availability
