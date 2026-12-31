module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieT

/-!
# Nonlinear part of the action in pair variables

After the tie (the quadratic change of variables of ADS X flat),
subtract off the base quadratic action, then substitute pair
injection. Here we need its first variation `gForce` and a Hessian
expression. The pair equation has weak form

```
 cbra t (pairMain x) + gForce F x t = 0.
```

Separately we use expanded forms. All are complex **bilinear**
convention (not sesquilinear), with `cbra` the elementary pairing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Action Null

/-- Raw perturbation of the Hessian at `v` (over the pump). -/
def rawB [RawKit] [Period] [StagePt] (v h t : RawField) : ℂ :=
  triThird v h t + quartFourth v v h t / 2

/-- The cubic part of the raw action (around the pump), polarized. -/
def cubic [RawKit] [Period] [StagePt] (v w x : RawField) : ℂ :=
  triThird v w x / 6

def quartic [RawKit] [Period] (v w x y : RawField) : ℂ :=
  quartFourth v w x y / 24

variable [Request] [Design] [Scene] [Null.Tie] [Ultra.UIdx] [Horizon]

/-- Return to raw variables `v` from `u`. -/
def tied (u : RawField) : RawField := u + tie u u

def tieDeriv (u h : RawField) : RawField := h + (2 : ℂ) • tie u h

variable [RawKit] [KitPt] [StagePt]

/-- Derivative in direction `t` after tie, less base quadratic action. -/
def gGrad (F u t : RawField) : ℂ :=
  rawVar F (tied u) (tieDeriv u t) - cbra t (opK u)

def gForce (F : RawField) (x t : RunField) : ℂ :=
  gGrad F (injectPair x) (injectPair t)

/-- The expression for the second derivative when `v` is critical. -/
def hessCore (u h t : RawField) : ℂ :=
  rawB (tied u) (tieDeriv u h) (tieDeriv u t) +
    cbra (tieDeriv u t) (opK (tieDeriv u h)) - cbra t (opK h)

attribute [irreducible] gGrad gForce hessCore

/-- The trilinear block to estimate, excluding source couplings.
It is symmetric (on proper inputs), with the K couplings corresponding
to three choices of low slot. -/
def gThree (x y t : RawField) : ℂ :=
  3 * cubic x y t +
    cbra t (opK (tie x y)) +
    cbra y (opK (tie x t)) +
    cbra x (opK (tie y t))

/-- The four-linear block to estimate (raw quartic treated separately).
It's arranged according to an exchange between two pairs. -/
def gFour (x y z t : RawField) : ℂ :=
  2 * cbra (tie z t) (opK (tie x y)) +
    6 * cubic (tie x y) z t +
    6 * cubic x y (tie z t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
