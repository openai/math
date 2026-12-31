module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.Step


open OAI.Analysis.AsymptoticField SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

namespace BiotSavart.NearlyInternal
open Set

variable [Scale]

def Shell.mask (h : 𝓡) (x : AsymptoticVector3) := cstep ((x ⬝ᵥ x) / h ^ 2 - 1)

/-- Kernel for the far part: Newton kernel cut off radially. -/
def cFar (h : 𝓡) (x : AsymptoticVector3) : 𝓡 :=
  cKernel (newtonKernel 0) x * Shell.mask h x

/-- Annular kernel, supported in ‖x‖ = ‖r‖, of size ‖r‖⁻¹. -/
def cAnn (r : 𝓡) (x : AsymptoticVector3) : 𝓡 :=
  -r * deriv (fun t => cFar t x) r

/-- Far potential. -/
def cLo (h : 𝓡) (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) : 𝓡 :=
  spaceIntegral (fun y => cFar h (x - y) * f y)

/-- Near potential. -/
def cHi (h : 𝓡) (f : AsymptoticVector3 → 𝓡) : AsymptoticVector3 → 𝓡 :=
  cNewton f - cLo h f

/-- The shell contribution to a differentiated potential. Integrate in
`dr/r`. -/
def cShell (vs : List AsymptoticVector3) (f : AsymptoticVector3 → 𝓡)
    (x : AsymptoticVector3) (r : 𝓡) : 𝓡 :=
  spaceIntegral (fun y => cds univ vs (cAnn r) (x - y) * f y)

/-- Newtonian potential, componentwise. -/
def vNewton (f : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => cNewton (fun y => f y i) x

def vLo (h : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => cLo h (fun y => f y i) x

def vHi (h : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => cHi h (fun y => f y i) x

/-- Far velocity, splitting `cBs`. -/
def cBsLo (h : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → AsymptoticVector3 :=
  ccurl univ (vLo h f)

end BiotSavart.NearlyInternal

end

end OAI.Analysis.PotentialTheory
