module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sync
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Average

/-!
# One edge at a root
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

open Ramp

namespace Trio

/-- A branch at a root on a cube, with width and charts.
Only the normalized wet unit on each axis is fixed (allows rescaling). -/
structure Bough (w : I → Wet R p) (i : I) where
  leaf : I
  ne : i ≠ leaf
  X : Fob p
  Y : Fob p
  root_wet : w i = X.wet R
  leaf_wet : w leaf = Y.wet R
  width : ℝ

end Trio
open Trio

variable {w : I → Wet R p} {i : I}

namespace Trio.Bough

variable (u v : Bough w i)

structure Joint : Prop where
  ne : u.leaf ≠ v.leaf
  all (j) : j = i ∨ j = u.leaf ∨ j = v.leaf

def Tall (box : I → Seg) : Prop :=
  u.X.kappa R * (box i).w + u.width < u.Y.kappa R * (box u.leaf).w

def Fits (f : Prof p) : Prop := 0 ≤ f ∧ wd f = u.width

end Trio.Bough

variable [R.World] [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable (box : I → Seg)

namespace Drama

def foot (u : Bough w i) : Subobject (A.sheet B w box) :=
  imageSubobject (A.pane B w box u.leaf (box u.leaf).lo
    ((box u.leaf).lo + u.width / u.Y.kappa R))

abbrev forkIdeal (u : Bough w i) (f : Prof p) (s : State p I) :=
  A.sync B i u.leaf u.X u.Y f s

abbrev fork (u : Bough w i) (f : Prof p) : Subobject (A.sheet B w box) :=
  A.forkIdeal B u f (State.canvas w box)

/-- Low-corner separation on tall boxes. -/
structure CornerLaw (w : I → Wet R p) (i : I) : Prop where
  single {u : Bough w i} {f} : u.Fits f → u.Tall box →
    IsCompl (A.foot B box u) (A.fork B box u f)
  double {u v : Bough w i} {f g} : u.Joint v → u.Fits f → v.Fits g →
    u.Tall box → v.Tall box →
    A.foot B box u ⊓ A.foot B box v ⊓ (A.fork B box u f ⊔ A.fork B box v g) = ⊥

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
