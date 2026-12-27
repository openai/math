module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ToScore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Indicator

/-!
Metric compatibility.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
open SharedCat

variable {L : Type*} [CompleteLattice L]
variable (f g : SimpleScore L) {a b : ℝ}

@[simp] theorem toScore_ind (x : L) : (ind x).toScore = Score.ind x := rfl

variable [MetricSpace L]

@[simp] theorem d₁_toScore : f.toScore.d₁ g.toScore = f.d₁ g := rfl

variable [LengthLattice L] [CompleteSpace L]

@[simp] theorem trace_toScore : f.toScore.trace = f.trace := by
  rw [Score.trace_layer f.bounded_toScore.l1]
  simp [trace,lovasz,apply_ite size]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
