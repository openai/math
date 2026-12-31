module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolGlass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Chant

/-!
# Forcing profile equations with a probe

Reflecting proof: response in cell coordinates (ADS hcell, iprice). The inputs
are probes and related changes of external field, level, or energies. We control
the response for the true profiles and compare to the leading response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Pr

variable [Through] [Tide]

namespace Seat

variable (s : Seat) (M : Meter) (t : Tune) (χ : Screen.Signal)

local notation "z" => s.solve M
local notation "cell" => s.form M.primary 0 (s.atZ z)

/-- Response in profile variables to a tune, via the true Jacobian. -/
def refrain : Vars :=
  s.returner M false (s.coded z t.ears ((cell).blow (t.kick (cell) χ)))

structure Resounds : Prop where
  fit : (s.venue M.r M.sat M.r).Fit (s.refrain M t χ)
  strike : (s.venue M.r M.sat M.r).Fit (s.strike t)
  ball : M.Ball (-M.D - M.H / 10000) (s.refrain M t χ)
  bright : M.Bright (-M.H / 10000) (s.refrain M t χ)
  leading : M.Bright (M.H / 4) (s.refrain M t χ - s.resolvent false (s.strike t))

end Seat

class PulseClearTheory [Chime] : Prop where
  pulse {s : Seat} {M : Meter} {t : Tune} {χ} :
    let x := s.form M.primary 0 (s.atZ (s.solve M))
    s.Head M true →
    t.Play x.can M.r s.ell χ →
    Price M.k t.ears →
    Sheaf.Fits x.can false M.r (x.blow (t.kick x χ)) →
    s.Resounds M t χ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
