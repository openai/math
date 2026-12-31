module

public import OAI.NumberTheory.Langlands.FRep.Fixed
public import OAI.NumberTheory.Langlands.UpperRam
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Swan conductor

Uses upper numbering. Valid for generalized Weil groups with compact inertia.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open UpperRam

variable {k : Type} [Field k] {W : Type*} [Group W] [TopologicalSpace W]
  [WeilDegree W] [UpperRam W]
  (X : FRep k W)

/-- Codimension of ramification invariants. -/
def ramCodim (r : ℝ) : ℝ := X.dim - (X.fixedDim (ram r) : ℝ)

/-- Swan conductor. -/
def swan : ℝ := ∫ r in Set.Ioi (0 : ℝ), X.ramCodim r

theorem Iso.ramCodim {X Y : FRep k W} (e : X.Iso Y) :
    X.ramCodim = Y.ramCodim := by
  funext r
  rw [FRep.ramCodim, FRep.ramCodim, e.dim, e.fixedDim]

theorem Iso.swan {X Y : FRep k W} (e : X.Iso Y) :
    X.swan = Y.swan := by
  rw [FRep.swan, FRep.swan, e.ramCodim]

end OAI.NumberTheory.Langlands.FRep
