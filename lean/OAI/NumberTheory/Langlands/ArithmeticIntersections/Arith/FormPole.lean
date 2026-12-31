module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Data.EReal.Operations

/-!
# Pole degree

Thin file defining the metric and completeness. To keep downstream definitions' imports
small, we define the metric by trying the pole formula (else using discrete);
`Form.edist_eq` proves that the definition in fact chose the pole formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {P Q : R.G}

namespace Form

/-- Pole degree of a generic arrow. -/
def pole (L : Form P) (M : Form Q) (f : Mor P Q) : ENNReal :=
  ((L.deg : EReal) - (L.bip M).d f.graph).toENNReal

open Classical in
@[instance_reducible] def discreteMetric (α : Type) : EMetricSpace α where
  edist x y := if x = y then 0 else ⊤
  edist_self _ := by simp
  edist_comm _ _ := by simp [eq_comm]
  edist_triangle x y z := by
    by_cases h : x = y
    · simp [h]
    · simp [h]
  eq_of_edist_eq_zero := by simp

open Classical in
instance : EMetricSpace (Form P) :=
  if h : ∃ s : EMetricSpace (Form P), ∀ L M,
    s.edist L M = L.pole M (aid _) + M.pole L (aid _)
  then h.choose else discreteMetric _

end Form

/-- Completeness of forms, equivalently completeness on each finite-distance component. -/
class FormComplete (R : Arith) : Prop where
  complete (P : R.G) : CompleteSpace (Form P)

attribute [instance] FormComplete.complete

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
