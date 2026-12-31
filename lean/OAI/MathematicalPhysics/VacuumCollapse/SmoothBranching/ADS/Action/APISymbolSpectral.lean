module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolHasMono
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI

/-!
# Spectral multipliers and homogeneous symbols
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RM.Charge

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Homogeneous version of the spectral multiplier theorem. -/
structure MonoWave (m : ℝ) (T : PerOp WaveIx WaveIx)
    (a : V 4 → Matrix WaveIx WaveIx ℂ) : Prop where
  main : Mono m T (fun _ _ => a)
  tt : Mono m (projectTT ⊚ T) (fun _ _ ζ => ttMat (space ζ) * a ζ)
  hel (s : Sense) : Mono m (helOp s ⊚ T) (fun _ _ ζ => helMat s (space ζ) * a ζ)

class MonoSpectral : Prop where
  fixed (m : ℝ) {g : Sense → ℝ → ℝ → ℂ}
    (h : ∀ s, ContDiff ℝ ∞ (fun z : ℝ × ℝ => g s z.1 z.2))
    (hs : ∃ C : ℝ, ∀ s x y, C < |x| → g s x y = 0) :
    MonoWave m (csp (fun s k n => (n : ℝ) ^ m • g s (tau k / n) (n : ℝ)⁻¹))
      (waveMat (waveHom m (fun s x => g s x 0)))
  cone {a b : ℝ} (ha : 0 < a) (hb : a < b) (hb' : b < 1) :
    MonoWave 0 (coneBump a b) (coneDiag a b)
  pole : MonoWave 0 poleCut (coneDiag 0.0005 0.001)
  sense : Mono 0 senseOp (fun _ _ _ => senseDiag fun s => s.val)
  op_d : Mono 1 opD symPi

attribute [charge_rule] MonoSpectral.sense MonoSpectral.op_d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
