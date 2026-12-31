module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-! Padded objective from `fc:C:descent` -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

variable {R : Arith}

/-- A cut to test against candidates from one position only. -/
structure Query (R : Arith) where
  P : R.Bundle
  hp : P.Neutral
  W : R.Bundle
  hw : 0 < W.rank
  X : (P.tensor W).Cut

namespace Query

variable (q : Query R)

/-- Cost budget (for rational X). -/
def K : ℝ := (q.P.rank * q.W.dPlus 0 - ((q.P.tensor q.W).d q.X).toReal) / q.W.rank

def e (Y : q.P.Cut) : ℝ :=
  dist ((tRight q.W.gen).sub Y) q.X / q.W.rank

/-- Unnormalized on the candidate side. -/
def err {Z : R.G} (T : Sb (q.P.gen ⊗ₒ Z)) : ℝ :=
  (WireSys.ofCategory R.G).replicaDist q.X T / q.W.rank

def ρ : ℝ := q.err q.X / q.W.rank

theorem err_nonneg {Z : R.G} (T : Sb (q.P.gen ⊗ₒ Z)) : 0 ≤ q.err T :=
  div_nonneg dist_nonneg q.hw.le

theorem e_nonneg (Y : q.P.Cut) : 0 ≤ q.e Y :=
  div_nonneg dist_nonneg q.hw.le

theorem ρ_nonneg : 0 ≤ q.ρ :=
  div_nonneg (q.err_nonneg q.X) q.hw.le

/-- Score ≥ m with distance penalty rate l, in the original search space. -/
def Hit (l m : ℝ) (Y : q.P.Cut) : Prop :=
  ↑(m + l * q.e Y) ≤ q.P.d Y

/-- Score ≥ m in the expanded search space with (not necessarily neutral) padding U.
In the application m will initially be −(K + l * ρ). -/
def Fit (l m : ℝ) (U : R.Bundle) (T : (q.P.tensor U).Cut) : Prop :=
  ↑(m * U.rank + q.P.rank * U.dPlus 0 + l * q.err T) ≤ (q.P.tensor U).d T

/-- Fit with some neutral padding, normalized, with cut rank lower bound. -/
def Post (l m r : ℝ) : Prop :=
  ∃ (U : R.Bundle) (T : (q.P.tensor U).Cut),
    U.Neutral ∧ U.rank = 1 ∧ q.Fit l m U T ∧ r ≤ rk T

end Query
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
