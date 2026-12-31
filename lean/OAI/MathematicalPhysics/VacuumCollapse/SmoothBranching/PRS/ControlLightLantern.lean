module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlStageFlame

/-!
# Leading wave

The exterior extension of all slot seeds. These come already synchronized
across echoes; the algorithm here needs no distinguished echo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace Control.Light
open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn)
open Optic
open Games

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable (s : Site)

/-- Self-leg seam point in zoom coordinates. -/
def port (i : UnitID) (h : Half) (l : Label) : V 4 :=
  s.way.zoom i (place s (here i h) l (s.way.seam i h))

/-- Read the amplitude datum at such a point. -/
def catchWave (i : UnitID) (h : Half) (v : WaveFn) (l : Label) (θ : ℝ) : Ten ℝ :=
  (s.way.link i (port s i h l))⁻¹ *ᵥ v (port s i h l, θ)

def seedPlan : Plan := ⟨.wave, Ask.run.cue, false⟩

def seedStart : Gain →ₗ[ℝ] Start where
  toFun d i h := catchWave s i h (s.seed d i)
  map_add' d e := by
    funext i h l θ
    simp only [catchWave, Site.seed, Through.Lamp.seed_add, Pi.add_apply, Matrix.mulVec_add]
  map_smul' c d := by
    funext i h l θ
    simp only [catchWave, Site.seed, Through.Lamp.seed_smul, Pi.smul_apply, Matrix.mulVec_smul,
      RingHom.id_apply]

/-- The first oscillatory amplitude. -/
def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.lantern : Gain →ₗ[ℝ] WaveFn :=
  (free s seedPlan).comp (seedStart s)

end Control.Light

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
