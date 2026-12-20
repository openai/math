module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Marker
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Narrow

/-! # Horizontal markers in the neutral category -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Literal marker pencil for use with the right action on restrictions. -/
abbrev Coh.nmarker (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.CoreBridge] (s : Finset ℕ) :
    Pen T W.N :=
  (W.marker T s).narrow W.Neutral

end OAI.NumberTheory.BSD.RADCOM
