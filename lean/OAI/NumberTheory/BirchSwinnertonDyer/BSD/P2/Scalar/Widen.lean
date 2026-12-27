module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorSystem.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Finish

/-! # Widening theorem -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar
open _root_.CategoryTheory CategoryTheory Log SharedCat

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [Controls P] [ControlsMass P] [ControlsLattice P]
variable [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}

instance : LatticeApart Pole where
  iff_inf := Pole.apart_iff

variable [LatticeApart P]
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {F : SensorSystem R C} {rk : Rank R}
variable {B : Bonus P Seam}

theorem widen (W : Scalar (WideNullLayout A Seam hr) L M) (pos : 0 < mass r)
    (sound : F.Sound L M rk) (data : W.NullData F B) :
    ∃ X : Scalar (WideLayout A Seam hr) L M,
      Nonempty ((X.restrict (wideNull_le_wide hr)).Eqv W) ∧
      X.GoodFrame ∧
      ∀ {I : Type} [Finite I] (k : AxBlock A I), IsProjectiveFrame 0 0 B.Rule (X.wide k) := by
  exact Widen.Seed.widen (L:=L) (M:=M) (hr:=hr) (C:=C) ⟨W,rk,F,B,pos,sound,data⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar
