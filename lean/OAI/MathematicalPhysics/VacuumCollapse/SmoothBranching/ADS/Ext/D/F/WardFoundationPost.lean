module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WardFoundationMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Sections for emission balances

ADS `demit`: depth increases inwards. The wave station belt includes
the center `C` and the glider stations, in the positive-depth region.
We use the quiet section at depth `C/2` as the outgoing end of our
integration interval. Inward, we can go through the positive end of
the station and continue into the prior work. For the compatible
rotations we measure at an incoming section well in this prior work.
For others we stop near the end of the station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
variable [Request] [Design] [Forecast] [Zoom]

namespace Ward
/-- Full station or one half. -/
abbrev Part := Option HalfBelt
end Ward

open Ward

namespace Gateway
variable (f : Gateway)

abbrev foreshore : K := f.center / 2
abbrev offing : K := 1.5 * f.c.d.Ldiam
abbrev headland : K := 1.2 * f.c.bedTop

/-- Area through which we follow echo ancestry for compatible rotations. -/
def anc : Set K :=
  {x | Fuzzy f.foreshore x ∧ Fuzzy x (2 * f.c.d.Ldiam)}

/-- From the outgoing through the slightly extended end of the station. -/
def fore : Set K :=
  {x | Fuzzy f.foreshore x ∧ Fuzzy x f.headland}

def shoal : Part → K
 | some .wire => f.center
 | _ => f.foreshore

def deep : Part → K
 | some .gate => f.center
 | _ => f.headland

end Gateway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
