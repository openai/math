module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Readout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Atlas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Reed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.OfferAPI.OfferAPI

/-!
# Reading off the static scalar diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith First

def Render (B : Base) (x : Hub B.R) (K : Set GField) (w : ℝ) : Prop :=
  Palettes.Good B.pal K ∧ x.Readout B.pal K w ∧
  ∀ I : Ribbon B.R.B, I.Valid → ∀ c,
    (x.atlas I c).Readout B.pal K (Real.exp c * w)

/-- Root diagram, with all its scalar law readouts.
For the box and index structure, see `Hub.Diagram`, `Children`, `IntegralSteps`. -/
def DiagramOn (B : Base) (x : Hub B.R) (K : Set GField) (w : ℝ) : Prop :=
  x.Rooted B.pal K 1 w ∧ Render B x K w ∧
    ∀ {v i}, Hop w v i → Render B (x.child i) K v

/-- Obtained by pairing, at the specified machine, field and width. -/
def OnStage (B : Base) [B.Valid] {o : OrdFrame} {T : PlaceTower}
    (M : Machine o T) (k : ℕ) (w : ℝ) (x : Hub B.R) : Prop :=
  ∃ (m : o.Axes) (_ : 0 < m.ρ) (W : o.Width) (_ : W.w = w)
    (X : B.R.Bundle) (P : ScorePair (M.Slab (T.K k) m W) X.Cut)
    (E : Reed (T.K k) X.Cut),
    M.Return B k m W (m.r (T.K k))⁻¹ X P ∧
    E.Full 1 w ∧ (M.reed (T.K k) m W).Sync E P ∧ x = Hub.ofReed X E

/-- Static scalar releases. -/
structure Viewpoint : Prop where
  /-- Works suffices for scalar law readout at any width, and atlas construction.
  In particular applies all along a valid spindle. -/
  render (B : Base) [B.Regular] [Full B.R] {x : Hub B.R} {K w} :
    x.Works B.pal K 1 w → ⊥ ∈ K → Render B x K w
  /-- A scalar diagram on every stage. -/
  stages (B : Base) [B.Valid] (o : OrdFrame) (T : PlaceTower) :
    ∃ M : Machine o T, M.Offer B ∧
      ∀ (k : ℕ) (w : ℝ), 0 < w →
        ∃ x : Hub B.R, OnStage B M k w x ∧ DiagramOn B x (.Iic (T.K k)) w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
