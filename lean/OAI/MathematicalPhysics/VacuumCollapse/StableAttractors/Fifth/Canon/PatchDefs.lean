module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthNilArcAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder

/-!
# Base geometry on the print patch, passed to jets: definitions
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open ER DualNumber
open Ep (K)

/-- Coefficient in `GFix.act`: the (constant) infinitesimal scaling of the
physical metric plus the relative variation of `s` (since `trim` freezes `s`). -/
@[expose] def GFix.boost (c : GFix) (b δ : Base) (x : X 4) : ℝ :=
  c.d + δ.s x / b.s x

variable [Epoch]

/-- Scalar version of `Jr`. -/
@[expose] def Js (x : ℋ (X 4)) (f : ℋ (X 4 → ℝ)) : Germ :=
  K.jet x (fun y => Complex.ofReal (f y))

/-- The scale, companion to the paired sheet. -/
@[expose] def Base.duoScale (b δ : ℋ Base) (x : ℋ (X 4)) : DGerm :=
  ⟨Js x b.s, Js x δ.s⟩

/-- Path of sheet germs. -/
@[expose] def Base.path (f : ℋ (ℝ → Base)) (x : ℋ (X 4)) : Sheet K.ArcJet :=
  fun i t => Base.germ (f t.val) x i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
