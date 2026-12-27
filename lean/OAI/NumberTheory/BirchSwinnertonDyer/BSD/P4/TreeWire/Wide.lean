module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laws

/-!
# Smooth Wide system of a tree wire

Coordinates and thresholds definitionally specified. Maps (unexposed)
computed using integral-model PMat cells in windows.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log

namespace TreeWire
variable {C : Context} (X : TreeWire C)

/-- Maps and laws. -/
noncomputable def fill : X.shape.Fill := by
  exact X.sealed

/-- The resulting Wide system. If the wire isn't valid, zero. -/
@[expose, instance_reducible] noncomputable def wide : Wide (Place ℚ) (Raw C.R.A) :=
  X.fill.wide

theorem isSplit : X.wide.IsSplit := X.fill.isSplit

@[simp] theorem wide_ceil : X.wide.ceil = X.ceil := by rfl

@[simp] theorem wide_floor : X.wide.floor = X.floor := by rfl

theorem wide_high : X.wide.High = X.High := by rfl

theorem wide_low : X.wide.Low = X.Low := by rfl

theorem wide_E (a) : X.wide.E a = (X.dressE a).raw := by rfl

theorem wide_B (v k l) : (X.wide.band v).B k l = (X.dressB v k l).raw := by rfl

end TreeWire
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
