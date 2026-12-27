module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellWindow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Origin.Origin

/-!
# Default choice of cell presentation

Unexposed bodies: these use the PMat implementation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log

namespace TCell

/-- Internal readiness test (regularity and concentration in singleton windows). -/
noncomputable def Ready (x : TCell) (C : Context) (s : Set ℝ) : Prop := by
  exact Origin.Ready x C s

/-- The default presentation of slot sections. -/
noncomputable def raw (x : TCell) (C : Context) (s : Set ℝ) : Raw C.R.A := by
  exact (Origin.projective x C s).val

/-- Section vanishing test in singleton windows (regularity but needn't concentrate). -/
noncomputable def Dark (x : TCell) (C : Context) (s : Set ℝ) : Prop := by
  exact Origin.Dark x C s

end TCell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
