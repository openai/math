module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.TrialAtmosphere
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Premiere
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload

/-!
# Weather fronts in the opening era

Chamber runs use imposed velocities compared against the literal
writer scores. Through that era the particular pulse representative
need not be identical with the literal score; they agree to rapid
precision. We record the link and global extensions with joint bounds.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

open PressureFeedback Cage RankOneShear

def Records (w : Field3) (I : ℕ → Set ℝ) (b : RepresentativeSequence (ℝ → R3 → R3)) : Prop :=
  ∀ ⦃T t Y y⦄, Represents T t → (Ev i, T i ∈ I i) → VRep Y y →
    VRep (fun i => b i (T i) (Y i)) (w t y)

structure Gentle (w : Field3) (C : ℝ) : Prop where
  reg : Regular (Function.uncurry w)
  jet (z) : JetBound {v | ‖v‖ ≤ C⁻¹} (Function.uncurry w) z C

variable [Overture] [Cloud]

class Front : Prop where
  fog : ∃ w, Gentle w (Real.exp (p.S 145.1)) ∧
    Records w (fun _ => Icc 0.02 0.055) (fun i => (Overture.minus i).H)
  main : ∃ w, Gentle w (Real.exp (p.S 209.7)) ∧
    Records w (fun _ => Icc 0.13 0.18) (fun i => (Overture.main i).H) ∧
    Records w (fun i => Iic (untilTime i)) Cloud.sky
  eco : ∃ v, Represents v (0 : CapsuleExposure.Bell.X) ∧ (∀ k, Rapid fun i => ‖(v i).order k‖) ∧
    (Ev i, ∀ t ∈ Ico 0.13 0.18, (Overture.main i).H t + (v i t : R3 → R3) = Cloud.sky i t)

open LayerGeneration Main

/-- The corresponding link during the preparation layer. -/
class Matinee [Downbeat] [Premiere] : Prop where
  error : Ev i, ∀ t ∈ Icc 0.18 (Downbeat.stop i), ∀ k,
    JetBoundOn k 2 (PhysicalCascade.cash 213.5 i)⁻¹ (Cloud.sky i t - (Premiere.program i).H t)
      univ (PhysicalCascade.high 955 i)⁻¹
  texture : Ev i,
    let d := Cloud.sky i - (Premiere.program i).H
    let span := Icc 0.18 (Downbeat.stop i)
    CxRPer ∞ (P i) d span ∧ ∀ t ∈ span, coordDivergence (d t) = 0

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
