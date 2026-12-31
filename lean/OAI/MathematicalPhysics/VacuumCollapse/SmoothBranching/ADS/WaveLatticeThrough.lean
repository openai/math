module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Through operators

Vocabulary for reflective proof. The operators in `Through` are used on
regular scalar densities. They act only on the nonconstant even harmonics.
See `ADS`: kernel on rays through the center.

We also introduce an axial symmetry predicate on the sphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

def KS2.Axial [Zoom] {α : Type*} (f : KS2 → α) : Prop :=
  ∀ θ x, f (KS2.rotate (KS3.az θ) x) = f x

namespace Wave

class Through where
  /-- Through operator K. -/
  val [Zoom] (τ : K) (ρ : KS2 → K) : KS2 → K
  /-- τ derivative. -/
  time [Zoom] (τ : K) (ρ : KS2 → K) : KS2 → K
  /-- Potential for the impact derivative, omitting a pole term. -/
  reg [Zoom] (τ : K) (ρ : KS2 → K) : KS2 → K
  /-- Inverse spherical Laplacian on the nonconstant even part. -/
  poisson [Zoom] (ρ : KS2 → K) : KS2 → K

/-- Potential for the impact derivative. With this sign the answer
pairs the spherical gradient with B (displacement −B). -/
def Through.impact [Through] [Zoom] (τ : K) (ρ : KS2 → K) : KS2 → K :=
  (-2 * (K.cos τ / K.sin τ)) • Through.poisson ρ + Through.reg τ ρ

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
