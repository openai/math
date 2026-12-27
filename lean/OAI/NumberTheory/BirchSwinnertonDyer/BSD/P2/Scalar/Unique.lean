module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CompareEqv

/-! # Widening uniqueness -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar
open CategoryTheory Log SharedCat

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [Controls P] [ControlsMass P] [ControlsLattice P]
variable [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}

/-- Wide framed scalar systems are determined by their wide-null
restriction. -/
theorem eqv_wideNull
    (X Y : Scalar (WideLayout A Seam hr) L M) [X.Framed] [Y.Framed]
    (e : (X.restrict (wideNull_le_wide hr)).Eqv (Y.restrict (wideNull_le_wide hr))) :
    ∃! g : X.Eqv Y, g.restrict (wideNull_le_wide hr) = e := by
  exact Widen.Unicity.unique X Y e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar
