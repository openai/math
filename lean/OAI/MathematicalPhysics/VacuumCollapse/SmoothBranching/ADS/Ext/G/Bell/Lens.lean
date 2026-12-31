module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Checkpoint

/-!
# Phase dictionaries: lens and concert variants

Basic definitions for the phase atlases of a Day.

In using ruling coordinates for the WKB ansatz, an angular label-frequency
tilt of size √F, superposed on a principal carrier at frequency F,
needs a diffraction correction to its phase. We package this with
a 3×3 matrix field (integral from the wall along a ray). This applies
to either family (outgoing / returning).

This file also includes the choice of which slots are active as the
stages are implemented.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK
open scoped Matrix

/-!
## Diffraction
-/

variable [Zoom] (g : KV 4 → KMat 4 4) (p : Pencil K) (s : Bool)

def safeRecip (a : K) : K :=
  a / (a^2 + K.smoothTransition (2 - 8*a^2))

def transverse (x : KV 4) : KMat 3 3 :=
  let dy (i : Fin 3) : KV 4 := fun j => difZ (fun z => p.y s z i) x (Pi.single j 1)
  Matrix.of (fun i j => dy i ⬝ᵥ ((g x)⁻¹ *ᵥ dy j))

/-- The diffraction matrix. Speed along a good ray has absolute value
at least 1/2, so the regularized reciprocal is the genuine one there. -/
def lens (x : KV 4) : KMat 3 3 :=
  ∫ᶻ r : K,
    let y := p.P s (ktx (p.q s x) (r • p.y s x))
    (-safeRecip (p.speed g s y) / 2) • transverse g p s y
  ∂(boxZ (K.pi/2) (srad x))

def diffraction (L : K) (v : KV 3) (D : KMat 3 3) : K :=
  v ⬝ᵥ (D *ᵥ v) / L

/-! ## Monochromatic phases -/

section
variable (c : Catalyst K) (r : ℝ)

/-- Principal angular coefficient vector after division by α. -/
def incline (m : WSlot K) (i : Fin 3) : KV 3 :=
  ((slope i * K.sqrt (m.wavenumber r)) / c.alpha r m) • m.tilt

def soloDiff (m : WSlot K) (i : Fin 3) : KMat 3 3 → K :=
  diffraction (c.hz r m i) (incline c r m i)

end

/-- Phase associated to a label; in the next-scale pending case this
will be the phase associated to the visitor angle. Includes the assigned
wall slope *as a function of Y*, not a change of pencil; even when not
using angled pencils we thus get the wall phase itself. -/
def mono (b : Ticks K) (c : Catalyst K) (r : ℝ)
    (l : Label K) (x : KV 4) : K :=
  c.labelPhase r l (b.u (p.q s x)) (p.y s x) +
    soloDiff c r l.slot l.leaf (lens g p s x)

/-! ## Concerts -/

/-- Regimes for the choice of available slots:
* top: all slots activated
* fine n: slots before activation index n fully available, and
  optionally one protected leaf in all later slots
* solo: only a single slot. Optionally remove mask restriction too.
For top and unprotected fine one pending label from the *next* scale
can be enabled (guest).

A separate argument will specify the guest or solo label. -/
inductive Concert
  | top (guest : Bool)
  | fine (n : ℕ) (shelter : Option (Fin 3)) (guest : Bool)
  | solo (broad : Bool)
  deriving DecidableEq

namespace Concert

def rate : Concert → ℝ
  | fine n .. => pace n
  | _ => 3*σG

def Ok : Concert → Prop
  | fine n w v => n ≤ nAct ∧ (v = true → w = none)
  | _ => True

def guest : Concert → Bool
  | top v | fine _ _ v => v
  | solo .. => false

def isSolo : Concert → Bool
  | solo .. => true
  | _ => false

def broad : Concert → Bool
  | solo b => b
  | _ => false

def shelter (c : Concert) (m : WSlot K) : Option (Fin 3) :=
  match c with
  | fine n w _ => if m.index < n then none else w
  | _ => none

def Admit (c : Concert) (l : Label K) (m : WSlot K) (i : Fin 3) : Prop :=
  match c with
  | top .. => True
  | fine n w _ => m.index < n ∨ w = some i
  | solo .. => m = l.slot

def Active (c : Concert) (l : Label K) (m : WSlot K) : Prop :=
  ∃ i, c.Admit l m i

end Concert

/-- Hard charge pair of one leaf. -/
def charge (i : Fin 3) : Fin 2 → K :=
  if i = 0 then Pi.single 0 1 else if i = 1 then Pi.single 1 1 else -1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell
