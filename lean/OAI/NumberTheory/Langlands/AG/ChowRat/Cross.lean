module

public import OAI.NumberTheory.Langlands.AG.ChowRat.ChowVouch

/-!
# Global branch calibration (Paper 4)
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG


namespace ChowRat
open Space

variable {k : Type} [Field k] {X Z Y W : Space k}

abbrev doublePoint (X : Space k) : X ⟶ X ×ₛ X :=
  prod.lift (𝟙 X) (𝟙 X)

abbrev doubleSet (X : Space k) : Set (X ×ₛ X).Pt :=
  Set.range (ptMap (doublePoint X))

abbrev coherentUnit (X : Space k) : G.all X :=
  G.cl _ (QC.unit X)

/-- Alternating Tor against the diagonal. `X` smooth, use the weak K
class of the diagonal structure sheaf (`diagonalClass`).
This result is viewed in G on the ordinary (not necessarily derived)
fiber product via dévissage. -/
def diagTor {i : Z ⟶ X} {f : Y ⟶ X} {a : W ⟶ Z} {b : W ⟶ Y}
    (_ : IsPullback a b i f) (D : WK (doubleSet X)) (ξ : G.all Z) : G.all W :=
  dev (prod.lift a b)
    (WK.cap Set.inter_subset_left (WK.pull (prod.map i f) Set.Subset.rfl D)
      (G.pull prod.fst Set.univ _ ξ))

/-- The supported K class of the structure sheaf of the diagonal. -/
def diagonalClass (D : WK (doubleSet X)) : Prop :=
  WK.gclass D = G.push (doublePoint X) _ _ (coherentUnit X)

variable (k) [ChowBM k] [Biv (Space k)] [Orientation k]
variable [ChowModelAPI k]

/-- Calibration for charge compatibility globally over a smooth base,
no closed-support restriction on the branch.
All QPs ordinary, `k` perfect of positive characteristic in the application.
-/
structure Cross : Prop where
  diag {X : Space k} [QP X] (hs : Smooth (toPt X)) :
    QP (X ×ₛ X) ∧ Smooth (toPt (X ×ₛ X)) ∧ ClosedImm (doublePoint X) ∧
    ∃! D : WK (doubleSet X), diagonalClass D
  calcTor {X Z Y W : Space k} [QP X] [QP Z] [QP Y]
      {i : Z ⟶ X} {f : Y ⟶ X} {a : W ⟶ Z} {b : W ⟶ Y} (q : IsPullback a b i f) :
    QP (Z ×ₛ Y) ∧ QP W ∧ ClosedImm (prod.lift a b) ∧ Flat (prod.fst : Z ×ₛ Y ⟶ Z) ∧
    Set.range (ptMap (prod.lift a b)) = ptMap (prod.map i f) ⁻¹' doubleSet X

  -- α ↔ ξ correspondence `α.eval (rrClass X) = G.rr Z ξ`
  character {X Z : Space k} [QP X] [QP Z] {d}
      (hs : Smooth (toPt X)) (hd : PureDim X d) (i : Z ⟶ X) :
    Function.Bijective (fun α : Op i => α.eval (rrClass X)) ∧
    ∀ (α : Op i) (ξ : G.all Z) (m : A X) (_ : m * multiplier X = 1),
      (α.eval (rrClass X) = G.rr Z ξ ↔
        α.eval (fundamental X) = (A.pull i m).eval (G.rr Z ξ))

  -- #charge:pullback
  pullback {X Z Y W : Space k} [QP X] [QP Z] [QP Y] {d}
      (hs : Smooth (toPt X)) (hd : PureDim X d)
      {i : Z ⟶ X} {f : Y ⟶ X} {a : W ⟶ Z} {b : W ⟶ Y} (q : IsPullback a b i f)
      (α : Op i) (ξ : G.all Z) (h : α.eval (rrClass X) = G.rr Z ξ)
      (D : WK (doubleSet X)) (hD : diagonalClass D) :
    α.act q (rrClass Y) = G.rr W (diagTor q D ξ)

end ChowRat
end OAI.NumberTheory.Langlands.AG
