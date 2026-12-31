module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthIncidentPullTen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRaster
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortDefs

/-!
# Tone

Acceleration from a spot, in centered print coordinates.
This is the signed ideal gleam, corrected to account for
displacement subtraction.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon ER

variable [Epoch]

section
variable [Cur]

abbrev centerCT (a : Bool) (n : ℤ) : CT → CT :=
  pullTenℂ (fromPrint a n)

def centerMap (a : Bool) (n : ℤ) (x : X 4) : Ten ℂ →L[ℝ] Ten ℂ :=
  pullSymℂ (jac (fromPrint a n) x)

theorem centerCT_eq (a : Bool) (n : ℤ) (u : CT) (x : X 4) :
    centerCT a n u x = centerMap a n x (u (fromPrint a n x)) :=
  pullTenℂ_eq _ _ _

def tone (a : Bool) (n : ℤ) (v : Low) (s : Spot) (sign : Bool) : CT :=
  centerCT a n (gleam v s n sign) +
    ShortWave.P (printBase a n v.lf).p (centerCT a n (gleamD v s n sign))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
