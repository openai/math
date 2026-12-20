module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Condition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Line
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DualAbelianFamily

@[expose] public section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

open La

variable {p : ℕ} [Fact p.Prime] (f : Family (Line.win p))

/-- On passage to the full geometric Laurent series field, the geometric
local condition consists of points specializing to zero on the Néron model. -/
def NearZero (D : Condition f.A) : Prop :=
  ∀ (v : Bool) (x : f.A.pt (tipg p v)), x ∈ D.geo v →
    ∃ (b : (Line.B p).X.pt (PowerSeries (k p))) (z : f.N.G.pt b)
      (h : b.map (algebraMap _ _) = ((Line.win p).j.pt (tipg p v)).map (lg p).subtype),
      f.N.G.map _ h z = f.N.G.map _ rfl (f.aU.pt rfl x) ∧
      f.N.G.map PowerSeries.constantCoeff rfl z = 0

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
