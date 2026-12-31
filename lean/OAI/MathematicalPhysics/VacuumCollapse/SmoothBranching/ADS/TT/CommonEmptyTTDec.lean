module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonReflection

/-!
# Two angular degrees on S³

Spatial two-tensors (in the right-invariant frame), particularly
for the transverse tracefree (TT) free wave spectrum in ADS qres.

We use two commuting degrees. The "right" degree is scalar degree
(componentwise in this frame), and the "left" degree is right
degree of the mirror-pullback tensor, or equivalently scalar degree
in the left-invariant frame.

Degree labels are double spins, i.e., natural numbers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false
@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

/-- Frame pullback by mirror at q: input value at the mirrored point. -/
def mirrorPoint (q : S3) (A : CM 3) : CM 3 :=
  let R := (Reflection.rot q).map Complex.ofReal
  Rᵀ * A * R

def mirror (f : S3 → CM 3) (q : S3) : CM 3 :=
  mirrorPoint q (f (S3.mirror q))

def flip (f : ESU → CM 3) (x : ESU) : CM 3 :=
  mirrorPoint x.2 (f (ESU.mirror x))

def Both (m k : ℕ) (f : S3 → CM 3) : Prop :=
  S3.HasDegree m f ∧ S3.HasDegree k (mirror f)

def leftProject (k : ℕ) (f : S3 → CM 3) : S3 → CM 3 :=
  mirror (S3.project k (mirror f))

def project (m k : ℕ) (f : S3 → CM 3) : S3 → CM 3 :=
  leftProject k (S3.project m f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
