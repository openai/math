module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Seed


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ReferenceMotion

open Cadence Ports HarmonicTransfer JoinedLayer BufferedCylinder Material Analysis.AsymptoticField
open LaunchLabels Set MovingDomain
open scoped Matrix Matrix.Norms.Elementwise FastCol

namespace Plate
variable [Scale] [Plate]

def pose (i : ℕ) (z : 𝓡 × AsymptoticVector3) : LeadingFrame.Pose :=
  ((play i).F z, MovingDomain.dot (play i).F z)

variable [p : Params] [Day] [Hall] [Farm]

abbrev tag := Real.exp (p.B 302)

class Receipt : Prop where
  pose_reg {i} : i ≤ t1.m → RegularOn (pose i) (LaunchDepth.Track.screen t1 i ×ˢ work)
  receipt {i} : i ≤ t1.m → ∀ x ∈ yard 8,
    ∀ s : Sheet 𝓡, s.dom ⊆ (LaunchDepth.Track.screen t1) i →
    (∀ t ∈ s.dom, ∀ w ∈ s.dir t, ‖w‖ ≤ reach t / tag) →
    LeadingFrame.Receipt .base s (d₁ i) (fun t => pose i (t, x))
  static {i} : i ≤ t1.m → ∀ x ∈ yard 8,
    LeadingFrame.Static (LaunchDepth.Track.screen t1 i) (fun t => pose i (t, x)) (spin x)
  neighbors {i} : i ≤ t1.m → ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ yard 8,
    ∀ y, y - x ∈ Geo.box (d₁ i t) (Real.exp (-p.B 380)) →
      LeadingFrame.Neighbors .base (d₁ i t) (pose i (t, x)) (pose i (t, y))
  jet {i} : i ≤ t1.m → ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ yard 8,
    JetBound (cone t (d₁ i t)) (pose i) (t, x) (tag * d₁ i t ^ 2)
  watch {i} : i ≤ t1.m → ∀ t ∈ (LaunchDepth.Track.screen t1) i, d₁ i t = 1 → ∀ x ∈ yard 8,
    ∀ j, JetBound (cone t 1) (Geo.dh j (pose i)) (t, x) tag
  filed {i} : i ≤ t1.m → ∀ t ∈ (LaunchDepth.Track.screen t1) i,
    ∀ s : Sheet AsymptoticVector3, s.dom ⊆ yard 8 →
    (∀ x ∈ s.dom, s.dir x ⊆ Geo.box (d₁ i t) tag⁻¹) →
    HasLineExtensionBound s (fun x => pose i (t, x))

end Plate
end PressureFeedback.ReferenceMotion

end

end OAI.MathematicalPhysics.NavierStokes
