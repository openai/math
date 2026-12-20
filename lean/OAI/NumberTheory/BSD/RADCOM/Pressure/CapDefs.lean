module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

/-! Capacity notation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

/-- Capacity: unpenalized pressure with an upper constraint, in width notation. -/
def Deg.cap {L : Type*} [LE L] [Len L] (D : Deg L ℝ) (x : L) (t : ℝ) : ℝ :=
  (D.restrict (· ≤ x)).H (-t)

abbrev Coh.cap (W : Coh) (A : W.C.Ob) : W.G.Cut → ℝ → ℝ :=
  (W.D A).cap

end OAI.NumberTheory.BSD.RADCOM
