module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Basic types and instances for the integral frame
-/

namespace BSD.P2.Realization

variable (R : Realization)

lemma mass_ref : mass R.ref = R.b := R.width_ref

lemma ref_pos : 0 < mass R.ref := R.mass_ref.symm ▸ R.b_pos

lemma ref_nn : 0 ≤ mass R.ref := R.ref_pos.le

/-- Type of the integral scalar. -/
abbrev FrameType :=
  Scalar (WideLayout ℝ Seam R.ref_nn) R.plot R.palette

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
