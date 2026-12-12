module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PeriodTile
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Detector

/-!
# The endpoint estimates

Predicates specifying bounds for each input cost on the tile,
for the recursive degree bounds as well as the termination
of listing. We collect these as `Goal`.

Extraction from proofs then gives recursive bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence.Groups Matrix Set

variable (T : Tile) (X : AffineSystem (T.ipow 1))
variable (e : TensorExpr)

abbrev Line : FI := .of Unit

/-- Mark with a short Hodge tensor v, such that the stabilizer G
of v has small flag orbit. -/
def Detects (b : ℕ) (m : ℕ) (s : X.H.Mark) : Prop :=
  ∃ (v : e.idx X.n → ℤ), ‖v‖ ≤ m ∧
    ((pan X.V e).fiber s).IsHodge (Int.cast ∘ v) ∧
    ∃ (G : Subgroup (GL X.n ℂ)), MumfordTate.Cuts G e v ∧
      orbitRank (tangent G) (X.V.fiber s).F ≤ b

/-- Distance smaller than the gap forces exact membership. -/
def Gap (n m : ℕ) (s : X.H.Mark) : Prop :=
  ∀ (v : e.idx X.n → ℤ), ‖v‖ ≤ n →
    Int.cast ∘ v ∈ ((pan X.V e).fiber s).W 0 →
    (∃ y ∈ ((pan X.V e).fiber s).F 0, dist (Int.cast ∘ v) y < 1 / (m+1 : ℝ)) →
    Int.cast ∘ v ∈ ((pan X.V e).fiber s).F 0

structure Goal (n m : ℕ) : Prop where
  bound : T.Bound n m
  detects (Y Z : Set (T.Ext 1 Line)) (h : T.IntInput n Y) (hc : AG.Comp Y Z)
    (j : X.patch) :
    Z ∩ T.fst ⁻¹' X.U j ⊆
      closure {z ∈ Z ∩ T.fst ⁻¹' X.U j |
        Detects T X e (T.amp Z) m (X.lift j (T.fst z))}
  gap (Y : Set (T.Ext 1 Line)) (h : T.IntInput n Y) (hf : Y.Finite)
    (z : T.Ext 1 Line) (hz : z ∈ Y) (j : X.patch) (hj : T.fst z ∈ X.U j) :
    Gap T X e n m (X.lift j (T.fst z))

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
