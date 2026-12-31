module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-!
# Uniform estimates in end coordinates

Use Cur to state uniformity via arbitrary sequences of points.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

/-- Through-order ordinary bounds for a field at arbitrary sequences of points. -/
abbrev OB {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι]
    (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E) (s : ℋ ℝ) : Prop :=
  ordinary.Sym k f x (fun _ => 1) s

/-- Change of chart for work on (spatial) scale D. -/
def zoom (D : ℝ) (p : X 4) : X 4 :=
  X.cons (p 0) (D • X.tail p)

/-- Zoom the metric; take D as the unit of length. -/
def scaled (D : ℝ) (g : X 4 → Mat 4) : X 4 → Mat 4 :=
  (D ^ 2)⁻¹ • pullMetric (zoom D) g

/-- Corresponding scaling for spatial data. -/
def rescaleData (D : ℝ) (d : CData (X 3)) : CData (X 3) :=
  (fun x => d.1 (D • x), fun x => D • d.2 (D • x))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
