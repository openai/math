module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Unpack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Bill

/-! # Arithmetic projections, on the rational side -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory Common P5.Libra

variable {C : Context} (B : Bead C)

/-- Projection for the double, thickness two. -/
abbrev flame (a : Rect.Caps) :=
  B.bill double 2 a ≫ (coil B).hom

/-- One Lie coordinate. -/
abbrev spark (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ Y.Lie) (a : Rect.Caps) (i : ι) :=
  B.bill Y.primary 1 a ≫ (B.projJ Y.primary).rational ≫ (rim B Y b).row i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
