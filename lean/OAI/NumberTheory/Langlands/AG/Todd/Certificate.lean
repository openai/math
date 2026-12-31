module

public import OAI.NumberTheory.Langlands.AG.Todd.Cotangent
public import OAI.NumberTheory.Langlands.AG.ChowRat.ChowVouch
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic

/-!
# Characterization of the Todd multiplier

This is an ordinary smooth QP comparison, not a definition
of the multiplier or of the charge.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.Todd
open _root_.CategoryTheory
open Space ChowRat

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]

/-- The inverse Todd factor for a root -v, in dimension d. -/
def inverseFactor (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R] (v : R) : R :=
  ∑ j ∈ Finset.range (d+1), (1 / (j+1).factorial : ℚ) • v ^ j

/-- Verification for a smooth QP space, pure of dimension `n`. -/
structure Certificate (X : Space k) [QP X] (n : ℕ) : Prop where
  /-- The value satisfies the classical formula on every smooth pure affine QP test
  splitting cotangent. -/
  normalization (B : CommAlgCat.{0} k) (x : X B) (L : Fin n → QC.Line (Spec B))
    (qp : QP (Spec B)) (smooth : Smooth (toPt (Spec B))) {d} (pure : PureDim (Spec B) d)
    (split : IsCotangent x (∀ i, (L i).sheaf.obj (𝟙 B))) :
    A.pull (ofPoint x) (multiplier X) * ∏ i, inverseFactor d (c1 (L i)) = 1
  /-- Such a test exists, with injective pullback from cohomology of X.
  In particular `normalization` singles out `multiplier X`. -/
  detects :
    ∃ (B : CommAlgCat.{0} k) (x : X B) (L : Fin n → QC.Line (Spec B)),
      QP (Spec B) ∧ Smooth (toPt (Spec B)) ∧ (∃ d, PureDim (Spec B) d) ∧
      IsCotangent x (∀ i, (L i).sheaf.obj (𝟙 B)) ∧
      Function.Injective (A.pull (ofPoint x))

end OAI.NumberTheory.Langlands.AG.Todd
