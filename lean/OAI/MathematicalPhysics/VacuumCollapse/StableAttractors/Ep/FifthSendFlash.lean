module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendStyle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLeaf -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterBare

-- internal

/-!
# Flash map

Price-stripped positive fundamental printing trace, as a function of
a glyph (physical label profile). This ideal map includes delivery
through **all** preceding wire chains, computing on the applicable LF
geometry.

See FlashKit for mapping properties, FlashInputs for the formula through
a bare row. Analytic dependence is in the plot sense; all claims (including
linearities) in powers.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

/-- The flash operator; can use a particular drive profile (positive,
in final socket price units) when called on a slot that needs a drive.
See `Ep.flash` for evaluation on a low prescription. -/
def flashAux [Epoch] [Cur] (e : LF) (d : Profile) (f : Fibre)
    (fast : Bool) (n : ℤ) (J : Glyph) : Profile := /-impl-/
  K.val ^ (χ / 2) •
    (finalGate f).bare e n (f.key fast) (flashLeaves e d f n J)

@[expose] section

/-- Needs a drive. -/
def flashUses (f : Fibre) (fast : Bool) : Bool :=
  f.doubled && !fast

def flashDrive (v : Low) (f : Fibre) (fast : Bool) (n : ℤ) : Profile :=
  if flashUses f fast then v.drive f.spout n else 0

def flash [Epoch] [Cur] (v : Low) (f : Fibre) (fast : Bool) (n : ℤ) (J : Glyph) : Profile :=
  flashAux v.lf (flashDrive v f fast n) f fast n J

end

/-- If both texts share the same row, there's just one glyph operator. -/
theorem flash_unswitched [Epoch] [Cur] (v : Low) {f : Fibre} (h : f.doubled = false) :
    flash v f false = flash v f true := /-impl-/ by
  funext n J
  simp only [flash, flashDrive, flashUses, flashAux, Fibre.key, h, Bool.false_and]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
