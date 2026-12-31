module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror

/-!
# Injection and extraction in pair variables

Compare ADS Y setup. We need an exact lifting, not an equivalence of
systems: a raw state `u` (after the nonlinear change of variables)
produces a pair `x` by `extractPair`; reinserting the pair by
`injectPair` recovers `u`. The diagonal operator on `x` then equals
the transpose-injected Hessian applied to `u`. The construction uses
the operator identities

```
 K U = V Π,   U V* + E K = Id,   E = R J R*.
```

Here `J` is a flip on the doubled state space; this trick allows us
to keep the lifted equation symmetric, without needing positivity
of the regular part `E`.

Also defined: reality, mirror, and wave cone conditions for the pair.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Action

instance : Swap EllIx := .sum
instance : Swap RunIx := .sum

def reflectEll (r : Reflection) : COp EllIx EllIx :=
  sumDiag (reflectState r) (reflectState r)

def reflectRun (r : Reflection) : COp RunIx RunIx :=
  sumDiag (reflectWave r) (reflectEll r)

/-- Reality and wall-reflection, plus wave component TT in the cone. -/
structure Aligned [Period] (w : ℝ) (x : RunField) : Prop where
  cone : InCone w (wavePart x)
  tt : IsTT (wavePart x)
  mirror : reflectRun .wall x = x
  real : cbar x = x

/-- Elliptic component involution `J`. -/
def ellFlip : COp EllIx EllIx :=
  sumCol sumRight sumLeft

variable [KitPt]

/-- Map `R` out of elliptic space. -/
def ellLift : COp EllIx RawIx :=
  sumRow 1 ((1 / 2 : ℂ) • regularE)

def injectPair : COp RunIx RawIx :=
  sumRow injectU ellLift

def extractPair : COp RawIx RunIx :=
  sumCol injectV† (ellFlip ⊚ (ellLift† ⊚ opK))

def pairMain : COp RunIx RunIx :=
  sumDiag opPi ellFlip

attribute [irreducible] reflectEll reflectRun ellFlip ellLift injectPair extractPair pairMain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
