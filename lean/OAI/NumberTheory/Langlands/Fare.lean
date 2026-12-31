module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabChart
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
public import OAI.NumberTheory.Langlands.Price.MassDef

/-!
# Fares on the closed tube

The measurements `Fare` for a priced object. In a chart over label cone `L`, extend
to the closed tube by pointwise limits (when these exist). Useful for collapse at
faces of label cones.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open Filter Topology

/-- Accounting triple (mass, charge, window measurements). -/
def Fare := ℝ × ℂ × (ℝ → ℝ)
  deriving TopologicalSpace, Nonempty

namespace Fare

instance : MulAction ℝ Fare := inferInstanceAs (MulAction ℝ (ℝ × ℂ × (ℝ → ℝ)))

def mk (m : ℝ) (Z : ℂ) (r : ℝ → ℝ) : Fare := (m, Z, r)

def m (w : Fare) := w.1
def Z (w : Fare) := w.2.1
def r (w : Fare) := w.2.2

/-- Increment estimate with mass monotonicity. -/
structure Rise (K : ℝ) (a b : Fare) : Prop where
  le : a.m ≤ b.m
  stamp (x) : ‖b.Z - a.Z‖ + |b.r x - a.r x| ≤ K * √(b.m * (b.m - a.m))

end Fare

variable {C : TriCat}

def _root_.OAI.NumberTheory.Langlands.Price.fare (P : Price C) (X : C) : Fare :=
  .mk (P.mass X) (P.Z X) (fun t => P.r t X)

variable {ι : Type} {L : Lab ι} (P : L.Chart C)

/-- Extended fare. To be used on `L.ctube`. -/
def Chart.fare (z : ι → ℂ) (X : C) : Fare :=
  limUnder (𝓝[L.tube] z) (fun w => (P.price w).fare X)

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
