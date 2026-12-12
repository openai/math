module

public import OAI.AlgebraicGeometry.ZilberPink.Conclusions
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.AffineCorrespondence
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Extraction

/-!
# Effective listing objective
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Analytic

namespace Assembly

open DegreeEstimates

structure Listing : Prop where
  bounds : ∀ T : Tile, T.Spec → Extracts T → T.Bounded
  algorithm : ∀ {S : Type} [Var S] [QForm S] {special : Set S → Prop}
    {n : ℕ} {j : S → CP (Fin n)}, Imm j → QMorph j →
    SpecialSpec special → (∀ W, special W → Defined W) →
    AffineTransfer special j (fun b => Extracts b.T ∧ Defined b.Q) → Algorithm special j
