module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonData
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramReindexing
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.External
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Dyadic

/-!
# Externalizing snapshots
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard

instance PointComparison.nonempty (i : Type) [Fintype i] [DecidableEq i] : Nonempty (PointComparison i) :=
  ⟨⟨1, MHS.step i 0, 1, 0, .zero⟩⟩

/-- Native predicate of compatibility of X → Y with rational b, complex A. -/
structure PointComparison.Agree {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (X : PointComparison i) (Y : PointComparison j) (b : Matrix j i ℚ) (A : Matrix j i ℂ) : Prop where
  P : Y.P.val * A = b.map (algebraMap ℚ ℂ) * X.P.val
  tr : Y.tr.val * b.map (algebraMap ℚ ℚ_[2]) = b.map (algebraMap ℚ ℚ_[2]) * X.tr.val
  M : X.M.IsHom Y.M (b.map (algebraMap ℚ ℂ))
  N : b * X.N = Y.N * b

abbrev internalDiagram [World] (i : Type) [FrameIx i] : Type := ★(PointComparison (⬡(ixOf i)).α)

section
variable [M : World] [Arith M] [TwoAdic M]
variable {K Pick : Type} [Field K] (σ : Pick → K →+* ★ℂ)

abbrev Diagram.ofIn (σ : Pick → K →+* ★ℂ) : Diagram where
  K := K
  C := ★ℂ
  D := ★ℚ_[2]
  Pick := Pick
  Turn := ★ℤ
  σ := σ

def ComparisonFamily.fromPointComparison (i : Type) [DecidableEq i] [Fintype i] [FrameIx i] (X : Pick → internalDiagram i) :
    ComparisonFamily (.ofIn σ) i where
  P p := asGL ℂ i ✧((⬡(X p)).P)
  H p := asGL ℂ i ✧((⬡(X p)).H)
  spin p τ := asGL ℂ i ✧((⬡(X p)).spin τ)
  move p n := asGL ℚ_[2] i ✧((⬡(X p)).move n)

variable [IndexWorld M]

open ComparisonFamily in
/-- Externalization rules. -/
class LocalComparison (σ : Pick → K →+* ★ℂ) : Prop where
  unit : fromPointComparison σ Unit (fun _ => ✧PointComparison.unit) = ComparisonFamily.unit _
  sum (i : Type) [DecidableEq i] [Fintype i] [FrameIx i]
    (j : Type) [DecidableEq j] [Fintype j] [FrameIx j]
    (X : Pick → internalDiagram i) (Y : Pick → internalDiagram j) :
    fromPointComparison σ (i ⊕ j)
      (fun p => ✧((⬡(X p)).sum ⬡(Y p))) =
    (fromPointComparison σ i X).sum (fromPointComparison σ j Y)
  tensor (i : Type) [DecidableEq i] [Fintype i] [FrameIx i]
    (j : Type) [DecidableEq j] [Fintype j] [FrameIx j]
    (X : Pick → internalDiagram i) (Y : Pick → internalDiagram j) :
    fromPointComparison σ (i × j)
      (fun p => ✧((⬡(X p)).tensor ⬡(Y p))) =
    (fromPointComparison σ i X).tensor (fromPointComparison σ j Y)
  dual (i : Type) [DecidableEq i] [Fintype i] [FrameIx i] (X : Pick → internalDiagram i) :
    fromPointComparison σ i (fun p => ✧((⬡(X p)).dual)) =
    (fromPointComparison σ i X).dual
  still (i : Type) [DecidableEq i] [Fintype i] [FrameIx i] (X : Pick → internalDiagram i) :
    (∀ p, ☆((⬡(X p)).N = 0)) → (fromPointComparison σ i X).Still
  reindex (i : Type) [DecidableEq i] [Fintype i] [FrameIx i] [Finite (ixOf i).E] (X : Pick → internalDiagram i) :
    fromPointComparison σ (ixOf i).E X = (fromPointComparison σ i X).reindex (toIx i)

  realizes (i : Type) [DecidableEq i] [Fintype i] [FrameIx i] (j : Type) [DecidableEq j] [Fintype j] [FrameIx j]
    (X : Pick → internalDiagram i) (Y : Pick → internalDiagram j)
    (f : Matrix j i K) (b : Matrix j i ℚ)
    (β : iMat ℚ j i)
    (std : asMat ℚ j i β = b.map (Rat.castHom (★ℚ)))
    (h : ∀ p, ∃ A : iMat ℂ j i, f.map (σ p) = asMat ℂ j i A ∧
      ☆((⬡(X p)).Agree ⬡(Y p) β A)) :
    (fromPointComparison σ i X).Realizes (fromPointComparison σ j Y) f (fun _ => b)
      (b.map (Rat.castHom (★ℚ_[2])))

end
end OAI.AlgebraicGeometry.ZilberPink.Availability
