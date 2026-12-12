module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Tile
public import OAI.AlgebraicGeometry.ZilberPink.Degree

/-! # Affinization of bridges -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set OAI.NumberTheory.Transcendence.Analytic
open _root_.AlgebraicGeometry.PSpace
open OAI.NumberTheory.Transcendence.Groups (FI)

variable {S : Type} [Var S]
variable (special : Set S → Prop)
variable {n : ℕ} (j : S → CP (Fin n))

structure AffineCorrespondence where
  T : Tile
  spec : T.Spec
  Q : Set (T.Ext 1 (FI.of (Fin n)))
  lc : ZLC Q
  sub : Q ⊆ T.space 1 (FI.of (Fin n))
  f : T.Ext 1 (FI.of (Fin n)) → S
  cont : @ContinuousOn _ _ (zar _) (zar _) f Q
  le {W : Set (T.Ext 1 (FI.of (Fin n)))} : ZI W → W ⊆ Q →
    (defect special (f '' W) : ℤ) ≤ T.defectZ W
  i : Fin n
  chart {x} : x ∈ Q → InChart (j (f x)) i
  norm {x} : x ∈ Q → normVec i (j (f x)) = T.snd x

def AffineTransfer (P : AffineCorrespondence special j → Prop) : Prop :=
  ∃ L : Finset (AffineCorrespondence special j), (∀ b ∈ L, P b) ∧
    ∀ Y Z : Set S, ZLC Y → Optimal special Y Z →
      ∃ b ∈ L, ∃ W, b.T.Opt (b.Q ∩ b.f ⁻¹' Y) W ∧
        zcl (b.f '' W) ∩ Y = Z ∧ b.T.defectZ W = defect special Z

end OAI.AlgebraicGeometry.ZilberPink
