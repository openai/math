module

public import OAI.ArithmeticGeometry.Langlands.Marker.Tag
public import OAI.NumberTheory.Langlands.EN.Thermo
public import Mathlib.Analysis.Real.Sqrt

/-!
# Normalized amplitude on replicated thermal tags
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Marker

open NumberTheory.Langlands.EN

namespace Tag

open NumberTheory.Langlands

variable {ι R : Type} [Finite ι] [AddCommGroup R] [Finite R]

/-- Thermal state at raw temperature, one tile. -/
def temp (u : Tag ι R) (G : Geo finiteKit) (t : ℝ) : State G (Lab.ofFinite (ι → R)) :=
  thermo G u.S u.T t

/-- Temperature denominator for M-fold replicated unit tags. -/
def denominator (G : Geo finiteKit) (R : Type) [Finite R] [Nonempty R] (M : ℕ) : ℝ :=
  Real.sqrt (2 * G.rate (Lab.ofFinite (Fin M → R)))

/-- Normalized thermal amplitude, on M tiles.
Use `0 ≤ a`; speed intended 1 if unit tag and word rate positive. -/
def amp (u : Tag ι R) (G : Geo finiteKit) (M : ℕ) (a : ℝ) :
    State G (Lab.ofFinite (Fin M → ι → R)) :=
  thermo G (.pi Set.univ (fun _ => u.S)) (.pi Set.univ (fun _ => u.T))
    (a / denominator G R M)

end Tag

end OAI.ArithmeticGeometry.Langlands.Marker

