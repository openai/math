module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICore

/-!
# Resonance normalization

Compare ADS `xlocal` §6. The wave electric amplitude and the
on-shell action flux, in the normalized signed-wave coordinates.
The flux identity includes its extension on the pole cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Matrix RM Micro
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-- Linearized curvature variable, `d₀ c + F`. -/
def phaseHigh [Period] : COp Ix.Phase Ix.F :=
  highDiffOp ⊚ phaseC + phaseF

/-- Negative boost component, temporal-spatial pair. -/
def electricRead : COp Ix.F (Fin 3 × Fin 3) :=
  MatOp.mmul fun _ => Matrix.of fun i j =>
    if j = .inl (i.1, Sum.inl i.2) then -1 else 0

def electricFactor (n : ℕ) : ℝ := electricScale * Real.sqrt ((n : ℝ)^3 - n)

def sumSigns : COp WaveIx (Fin 3 × Fin 3) :=
  MatOp.mmul fun _ => Matrix.of fun i j => if i = j.2 then 1 else 0

def electricSum : COp WaveIx (Fin 3 × Fin 3) :=
  sumSigns ⊚ csp (fun _ _ n => electricFactor n)

class Resonance [RawKit] [Vac] : Prop where
  flux [Period] :
    freeU† ⊚ (projectPhase† ⊚ (phaseY ⊚ (projectPhase ⊚ freeU))) =
      senseOp ⊚ (poleCut ⊚ (poleCut ⊚ projectTT))
  electric [Period] {x : Wave}
      (h : ∀ s, Fits (full s) x) (ht : projectTT x = x) (hd : opD x = 0) :
    electricRead (phaseHigh (projectPhase (freeU x))) = electricSum x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
