module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarConsole

/-!
# Full residual at fixed axes

ADS qscreen, iprice and qpre.

Combine the bare residual and the control gradient as in the work
identity. In particular, with wall-drive momentum coefficient
`3*(1+σ.d0)` this convention gives reciprocity without an additional
sign or scalar between the control and wall responses.

Also, a compatibility preparation for prescribed forcing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

def here (Q : KMat 3 3) (b : Burden) : Pair :=
  dome ftn Q b.1 b.2

/-- Inside the kinematic and wall constraints. The extra analytic width
is asked for right around the cabin; width requirements elsewhere will
depend on the application. -/
structure Inside (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden) : Prop where
  worthy : N.q.Worthy
  axes : Qᵀ * Q = 1 ∧ Q.det = 1
  fit : FitG σ gate b.1
  cleanG : Clean σ.ν b.1
  neat : NeatB ftn b
  fits : Fits N.q (here Q b)
  wide : Wide cycle N.q.width (here Q b)
  cal : Cal N (here Q b)

structure Tangent (N : Panel) (σ : Speed) (Q : KMat 3 3) (b h : Burden) : Prop where
  fit : FitH σ gate h.1
  cleanH : CleanVar σ.ν b.1 h.1
  neat : NeatB ftn h
  fits : dFits N.q (here Q b) (here Q h)
  wide : Wide cycle N.q.width (here Q h)

def scale (σ : Speed) : K :=
  3 * (1+σ.d0) / (2*ftn^2)

variable [Feedback]

def feed (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden) (χ : Signal) : Burden :=
  scale σ • outerB ftn Q (impulse N (here Q b) χ)

/-- Full residual. -/
def load (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden) (χ : Signal) : Burden :=
  clean N.q σ.ν ftn Q b.1 b.2 + feed N σ Q b χ

/-- Linearization in the fields, at fixed axes and control. -/
def dLoad (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden) (χ : Signal) (h : Burden) : Burden :=
  dClean N.q σ.ν ftn Q b.1 b.2 h.1 h.2 +
    scale σ • outerB ftn Q (dImpulse N (here Q b) χ (here Q h))

/-- Exact solution. -/
structure Quiet (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden) (χ : Signal) : Prop
    extends Inside N σ Q b where
  tone : Tone N χ
  van : SameB ftn (load N σ Q b χ) 0

/-! ## Preparing a force -/

/-- Gauge pairing defect to repair for an interior bulk force
(must already include any cutoff; units are those of `Lab.res`). -/
def defect (Q : KMat 3 3) (b : Burden) (f : LabTen) : Defect := fun x =>
  let g := (here Q b).1
  (2 : K) • (g x *ᵥ Ext.EE.Spot.divDen g (innerF ftn Q f) x)

/-- A derivative-free presentation (except for a cutoff derivative).
Here ζ is the cutoff as a function of inner radius, f the **uncut**
force satisfying the divergence equation in its region. -/
def cutDefect (Q : KMat 3 3) (b : Burden) (ζ : K → K) (f : LabTen) : Defect := fun x =>
  (2 * difZ ζ (AxK.srad x) 1) •
    ((here Q b).1 x *ᵥ innerF ftn Q f x *ᵥ AxK.dr x)

/-- Repair the forcing for compatibility, given the defect. -/
def prepared (N : Panel) (Q : KMat 3 3) (b : Burden) (f : LabTen) (D : Defect) : Burden :=
  (f,0) + outerB ftn Q (patch N (here Q b) D)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk
