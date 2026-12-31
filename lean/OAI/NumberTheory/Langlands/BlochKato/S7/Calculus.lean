module

public import OAI.NumberTheory.Langlands.FuelChainDefs
public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Raw variational formula and ascending slopes (API)

Paper 9, end S6 (in support of S7).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open scoped ENNReal
open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Finite test filtration. -/
structure Test (p : L → Prop) (X : Score2 L) : Prop where
  step : X.FiniteStep
  cuts (s : ℝ) : p (X.ge s)

/-- Score interpolation of raw cut payoff `d`; used only on finite flags. -/
def wage (d : L → ℝ) (X : Score2 L) : ℝ :=
  ∫ t, (d (X.ge t) - if t ≤ 0 then d ⊤ else d ⊥)

/-- Raw ascending slope bounded by `b`. -/
def Rise (p : L → Prop) (d : L → ℝ) (X : Score2 L) (b : ℝ) : Prop :=
  ∀ Y, Test p Y → wage d Y ≤ wage d X + b * dist Y X

/-- Raw variational formula on a lattice of tests, without regularity assumptions. -/
structure Calculus (p : L → Prop) (d : L → ℝ) : Prop where
  raw : GoodRaw p d
  point {n} (C : FlagChain L n) (hc : ∀ k, p (C.cut k)) {s} (hs : Antitone s) :
    Test p (C.point s) ∧ wage d (C.point s) = C.readout d s
  variational :
    (fuel p d : EReal) = ⨆ X, ⨆ (_ : Test p X), ↑(2 * wage d X - dist X 0 ^ 2 : ℝ)
  level {b : ℝ} (hb : 0 ≤ b) :
    fuel p d ≤ ENNReal.ofReal (b ^ 2) ↔ ∀ X, Test p X → wage d X ≤ b * dist X 0
  add {X Y} (hx : Test p X) (hy : Test p Y) :
    Test p (X + Y) ∧ wage d X + wage d Y ≤ wage d (X + Y)
  scale {X} (hx : Test p X) {a} (ha : 0 ≤ a) :
    Test p (X.scale a) ∧ wage d (X.scale a) = a * wage d X
  coarsen {n} (C : FlagChain L n) (hc : ∀ k, p (C.cut k)) :
    fuel p d ≤ C.chainFuel p d
  slope {n} (C : FlagChain L n) (hc : ∀ k, p (C.cut k)) {s} (hs : StrictAnti s)
      {b : ℝ} (hb : 0 ≤ b) :
    Rise p d (C.point s) b ↔ C.chainFuel p d ≤ ENNReal.ofReal (b ^ 2)

end OAI.NumberTheory.Langlands.BlochKato.S7
