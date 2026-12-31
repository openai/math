module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork

/-!
# Low data and prescriptions for the radiation system

The external LF datum contains three
increments (metric at `g0`, two settings fields relative to their
readings at `gStar`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth ER

variable [Epoch] [Cur]

def metric (l : LF) : TenF :=
  g0 + fun x => (l x).1

def frozen (l : LF) : Frozen where
  a := frozenStar.a + fun x => (l x).2.1
  lam := 0
  f := frozenStar.f + fun x => (l x).2.2

/-- Pack a metric increment at `g0` with settings read using a
metric increment at `gStar`. -/
def atLF (g h : TenF) : LF :=
  let r := law.freeze (gStar + h)
  fun x => (g x, r.a x - frozenStar.a x, r.f x - frozenStar.f x)

/-- LF datum from the actual metric increment (at `gStar`). -/
def fullLF (v : TenF) : LF :=
  atLF ((gStar - g0) + v) v

/-- Extend from the working domain. -/
def outward (h : TenF) : TenF := K.extend (workH 20) h

/-- Smooth at cap z. -/
def low (h : TenF) : TenF :=
  K.blur .back (K.val ^ (-z)) (outward h)

/-- LF datum using only the low part of a metric variation,
but readings on the actual variation. -/
def lowLF (h : TenF) : LF :=
  atLF (low h) h

/-- Linear prescription. -/
def linLowLF (h : TenF) : LF :=
  let r := varFreeze h (scaleCoeff h)
  fun x => (low h x, r.a x, r.f x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
