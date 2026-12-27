module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Shot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Blades
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Solvable


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.P4.Interp

/-- Bridge for a fixed curve and solvable tower. -/
theorem exists_fixed (W : Site) (x z : W.U.pts DoubledBase)
    (Y : System W) {D : ℕ} (hY : Y.IsSolvableCover D) :
    ∃ (B : Blades) (L : Along B.T Y), B.Anchors (L.target.onPts _) x z := by
  exact Slicing.fixed_blades x z (Slicing.splits hY)

end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
