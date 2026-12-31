module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellUI

/-!
# Tilted triad phase

The phase used for meromorphic continuation, written by powers of a.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

open scoped Matrix

variable (d : Day)

def W (t : Tilt) (s : Bool) (e : KV 3) (x : KV 4) :=
  e ⬝ᵥ (Bell.lens d.g (d.fleet.pen t) s x *ᵥ e)

variable (m : WSlot K)

def crestPen := d.fleet.pen (Tilt.snap m.ell)

def crestU (s : Bool) (x) := d.booth.u ((d.crestPen m).q s x)

def crestLaunch (s : Bool) (x) :=
  m.launchPhase 1 (d.crestU m s x) ((d.crestPen m).y s x)

def crestA (i : Fin 3) (s : Bool) (x) :=
  lambda i * d.crestU m s x

def crestB (i : Fin 3) (s : Bool) (x) :=
  slope i * (K.sqrt (m.wavenumber 1) * (m.tilt ⬝ᵥ (d.crestPen m).y s x))

def crestC (i : Fin 3) (j : K) (s : Bool) (x) :=
  (if i = 0 then d.crestLaunch m s x else 0)
    + j * (clockHz 1 false * d.crestU m s x)
    + ((slope i)^2 / lambda i) * (m.wavenumber 1 * d.W (Tilt.snap m.ell) s m.tilt x)

/-- Tilted phase for one leaf with clock harmonic j. -/
def crest (i : Fin 3) (j : K) (s : Bool) (a : K) (x) :=
  d.crestA m i s x / a^2 + d.crestB m i s x / a + d.crestC m i j s x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
