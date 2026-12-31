module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.ExistDefs
public import OAI.NumberTheory.Langlands.Tensor.Format.Local
public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison

/-!
# Raw scalar volume from a price in the plane
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Tensor

namespace Tri

variable {F R B C : Type}

/-- Format for tri-array with row leg at `J` along real axis, bath at `I`, columns at zero. -/
def fmt (J : ℝ) : Format ℂ (R × B × C) :=
  (Format.single (J : ℂ)).prod ((Format.single Complex.I).prod (.single 0))

def entries (X : Tri F R B C) (i : R × B × C) : F :=
  X.mat (i.1,i.2.1) i.2.2

def scores (X : Tri F R B C) (i : R × B × C) : ℝ :=
  X.score i.2.2

theorem scores_local (X : Tri F R B C) (J : ℝ) : (fmt J).LocalSum X.scores :=
  .site 0 fun _ _ h => congrArg X.score (h.2.2 (Finset.mem_singleton_self _))

variable [Field F] [Fintype R] [Fintype B] [Fintype C]

def priced (X : Tri F R B C) (p : Price ℂ F) (J : ℝ) : ℝ :=
  (p.score (fmt J) X.entries X.scores).unbotD 0

def centered (X : Tri F R B C) (p : Price ℂ F) (J : ℝ) : ℝ :=
  X.priced p J - J * Real.log (Fintype.card R)

/-- Raw volume for a single finite tensor. -/
def vol (X : Tri F R B C) (p : Price ℂ F) : ℝ :=
  limUnder atTop (X.centered p)

end Tri
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
