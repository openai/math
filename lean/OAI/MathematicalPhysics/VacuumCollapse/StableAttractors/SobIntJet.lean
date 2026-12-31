module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Differentiation through integrals and sums
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Can pass coordinate derivatives under the integral. -/
structure IntJet {α : Type*} [MeasurableSpace α] (k : ℕ∞) (μ : Measure α)
    (f : E → α → F) (x : E) : Prop where
  reg : CAt k (fun x => ∫ y, f x y ∂μ) x
  int (w : List ι) (hw : w.length ≤ k) :
    Integrable (fun y => pds w (fun x => f x y) x) μ
  pds (w : List ι) (hw : w.length ≤ k) :
    pds w (fun x => ∫ y, f x y ∂μ) x = ∫ y, pds w (fun x => f x y) x ∂μ

/-- Can pass coordinate derivatives under the sum. -/
structure SumJet {α : Type*} (k : ℕ∞) (f : E → α → F) (x : E) : Prop where
  reg : CAt k (fun x => ∑' y, f x y) x
  abs (w : List ι) (hw : w.length ≤ k) :
    Summable (fun y => ‖pds w (fun x => f x y) x‖)
  pds (w : List ι) (hw : w.length ≤ k) :
    pds w (fun x => ∑' y, f x y) x = ∑' y, pds w (fun x => f x y) x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
