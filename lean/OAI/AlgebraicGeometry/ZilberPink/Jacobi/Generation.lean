module

public import OAI.AlgebraicGeometry.ZilberPink.Period.PlusTate
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration

/-!
# Interface from Jacobi atom geometry to generation

`GenerationCriterion` means successful generation (conclusion `Q`), after a
possible base shrinking, starting from the anchor condition.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open Period Tangent

variable [Current]

/-- Anchored period systems with unit injection, after shrinking,
satisfy the qualification. Also with Tate added, in presence of a
Tate injection into End. `D` is an intermediate property (after
shrinking, before bundling instruments). -/
def GenerationCriterion (Q : {i : FI} → AffineSystem i → Prop) : Prop :=
  ∃ D : (S : Hall) → (m : FI) → Panel 2 S m → Prop,
    (∀ (S : Hall) (m : FI) (V : Panel 2 S m),
      Anchor V →
      ∃ d : S.A, d ≠ 0 ∧ ∀ (S' : Hall) (g : Pass S' S),
        IsUnit (g.ψ d) → D S' m (V.pull g)) ∧
    (∀ (i : FI) (X : AffineSystem i), D X.H X.n X.V → X.Good →
      (∀ u : (Panel.tate _ _ 0).Map X.V, u.Mono →
        Q X ∧
        (∀ t : (Panel.tate _ _ 1).Map (X.V.tensor X.V.dual), t.Mono →
          Q X.plusTate)))

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection
