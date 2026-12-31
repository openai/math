module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineHubFreight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFreeArc

/-!
# Station operator on packets

Define the common gradient quantity built from the nonlinear driven solution.
It is used in the bulk of the reflecting proof, both for construction of
station solutions and for prepayment. Solving for vanishing of this quantity
will in particular give zero drive.

There are versions for the regular wave problem and for the screen problem,
and the latter can incorporate control terms. `Helm` allows packaging these
options.

We also use the corresponding gradient at quartic-action level.
It too is defined via driven solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Screen Lab Echo

variable [Request] [Design] [Block]

/-- Station operator configuration. Use zero signal χ in the absence
of controls. -/
@[ext (iff := false)]
structure Helm where
  pilot : Option Pilot
  marks : Option Marks
  χ : Signal

/-- Normalization: with controls χ for the station we actually feed
`controlFactor • χ` to the screen solver. This compensates both the
drive-reporting factor and the amplitude, in insertion identities. -/
def controlFactor [OptNorm] [SecNorm] : K :=
  (-(2 * K.real qOpt * amp ^ 4)) / K.real qDrive

namespace Helm

def natural : Helm := ⟨none, none, 0⟩

def plain (q : Pilot) : Helm := ⟨some q, none, 0⟩

def play (q : Pilot) (M : Marks) (χ : Signal) : Helm :=
  ⟨some q, some M, χ⟩

def effective [OptNorm] [SecNorm] (d : Helm) : Signal :=
  controlFactor • d.χ

end Helm

variable [Loom] [OptNorm] [SecNorm] [Tidy] [Portal]

def Helm.metric (d : Helm) (s : Strip) (σ : Speed) (Λ : WallTen) : LabTen :=
  match d.pilot with
  | none => regular s σ Λ
  | some q => grow q s σ Λ d.marks d.effective

namespace Boat

/-- Regular solution varying the overall amplitude. -/
def regAt (v : Boat) (a : K) (s : Strip) : LabTen :=
  regular s (dial v.speed a) (a • v.mom)

/-- Distinguished regular solution, at station amplitude.
Intended for packets not requiring the extended mode. -/
def reg (v : Boat) : LabTen :=
  regular (Strip.base v.grid) v.actual v.target

/-- Distinguished solution (regular or screened), at station amplitude.
Intended for packets not requiring the extended mode. -/
def head (v : Boat) (d : Helm) : LabTen :=
  d.metric (Strip.base v.grid) v.actual v.target

def driveAt (v : Boat) (d : Helm) (s : Strip) : WallTen :=
  drive v.actual (d.metric s v.actual v.target)

/-- Wave gradient. -/
def G (v : Boat) (d : Helm) : Bank :=
  v.grid.report (v.driveAt d v.grid.skim)

def drive3 (v : Boat) (s : Strip) : WallTen :=
  driveCoef 3 v.speed (fun a => v.regAt a s)

/-- Wave gradient at quartic level (cubic order in the amplitude). -/
def G4 (v : Boat) : Bank :=
  ((-K.real qDrive) / (2 * K.real qOpt)) • v.grid.extract (v.drive3 v.grid.skim)

end Boat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
