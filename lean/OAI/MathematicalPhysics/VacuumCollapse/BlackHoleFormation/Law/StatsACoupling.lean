module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
The Brownian coupling conclusion in VI.B, with witnesses modeled directly as
a joint measure on the labels and continuous path space.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option autoImplicit false

@[expose] public section

abbrev WPath := C(ℝ≥0, ℝ)
instance : MeasurableSpace WPath := borel WPath
instance : BorelSpace WPath := ⟨rfl⟩

def Wiener (μ : Measure WPath) : Prop := IsBrownianReal (fun t w => w t) μ

def Coupling {α : Type} [MeasurableSpace α] (μ : Measure α) (G : α → WPath → Prop) : Prop :=
  ∃ ν : Measure (α × WPath), ν.fst = μ ∧ Wiener ν.snd ∧ ∀ᵐ p ∂ν, G p.1 p.2

/-- Evaluate at a real (negative inputs clipped). -/
def WPath.val (w : WPath) (t : ℝ) : ℝ := w t.toNNReal

@[simp]
lemma WPath.val_coe (w : WPath) (t : ℝ≥0) : w.val t = w t :=
  by simp [val]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
