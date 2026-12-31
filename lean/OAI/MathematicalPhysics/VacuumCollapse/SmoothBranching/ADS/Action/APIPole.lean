module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIResonance

/-!
# Raw pole reduction

Before normalization and penalty. Compare ADS `xlocal` §6.

`rawGaugeC`: gauge directions splitting a free potential (arbitrary
function), jointly with pure closed connections. `poleZ`: lift of signed
transverse-traceless amplitude, including the pole cutoff; `poleTest`:
its signed flux dual. Together these account for the entire smooth kernel
of `phaseK` on admissible phases.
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

class RawPole where
  rawGaugeC [Period] : COp Ix.c Ix.Phase
  poleZ [Period] : COp WaveIx Ix.Phase

export RawPole (rawGaugeC poleZ)

def poleTest [RawPole] [Period] : COp WaveIx Ix.Phase :=
  phaseY ⊚ (poleZ ⊚ senseOp)

class RawPoleAPI [RawPole] : Prop where
  gauge_K [Period] : phaseK ⊚ rawGaugeC = 0
  gauge_proj [Period] : phaseProj ⊚ rawGaugeC = rawGaugeC
  gauge_C [Period] : phaseC ⊚ rawGaugeC = 1
  gauge_F [Period] : phaseF ⊚ rawGaugeC = -highDiffOp
  gauge_bar [Period] : barMat rawGaugeC = rawGaugeC
  gauge_reflect [Period] (r) : rawGaugeC ⊚ flipC r = reflectPhase r ⊚ rawGaugeC
  gauge_flux : ∃ T : PerOp Ix.c Ix.Phase, Station 0 T ∧
    ∀ [Period], phaseY ⊚ rawGaugeC = phaseK ⊚ T

  reduction [Period] : phaseK ⊚ poleZ = poleTest ⊚ opD
  flux [Period] : poleTest† ⊚ poleZ = poleCut ⊚ (poleCut ⊚ projectTT)
  proj [Period] : phaseProj ⊚ poleZ = poleZ

  tt [Period] : poleZ ⊚ projectTT = poleZ
  cone [Period] : poleZ ⊚ coneCut 0.001 = poleZ
  bar [Period] : cbarMat poleZ = poleZ
  reflect [Period] (r) : poleZ ⊚ reflectWave r = reflectPhase r ⊚ poleZ

  electric [Period] {x : Wave}
      (h : ∀ s, Fits (full s) x) (ht : projectTT x = x) (hd : opD x = 0) :
    electricRead (phaseHigh (poleZ x)) = electricSum x

  ker [Period] {f : PhaseField}
      (hf : ∀ s, Fits (full s) f) (hp : phaseProj f = f) (hk : phaseK f = 0) :
    ∃ (x : Wave) (c : CField Ix.c) (a : CField Ix.a),
      (∀ s, Fits (full s) x) ∧ (∀ s, Fits (full s) c) ∧ (∀ s, Fits (full s) a) ∧
      projectTT x = x ∧ opD x = 0 ∧ connDiffOp a = 0 ∧
      f = poleZ x + rawGaugeC c + phaseA† a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
