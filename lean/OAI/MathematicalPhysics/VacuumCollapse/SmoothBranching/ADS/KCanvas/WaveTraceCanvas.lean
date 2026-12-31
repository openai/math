module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Canvas coordinates for the symbolic fields

As in `Canvas`, in AdS units. We interpret a compact Cartesian metric
in exponential coordinates (`factor = cos χ`), usable through the wall.
To work in a stereographic chart see `toDisk` and `pullback`. Note
there is no change of conformal convention in that pullback, since
the defining functions correspond exactly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KCanvas

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Points through the wall (a price neighborhood). -/
def band (w : ℝ) : Set (KV 4) :=
  {p | AxK.srad p ≤ K.pi/2 ∨ High w (AxK.srad p - K.pi/2)}

def toDisk (p : KV 4) : KV 4 := KESU.stereo (KESU.exp p)

def factor (p : KV 4) : K := K.cos (AxK.srad p)

/-- Physical representative in the interior. -/
def phys (g : KV 4 → KMat 4 4) (p : KV 4) : KMat 4 4 :=
  (factor p ^ 2)⁻¹ • g p

def pullback (f : KV 4 → KV 4) (g : KV 4 → KMat 4 4) (p : KV 4) : KMat 4 4 :=
  let J := Cal.Jac f p
  Jᵀ * g (f p) * J

/-- Reference compact background. -/
def emptyMetric : KV 4 → KMat 4 4 := pullback toDisk kBg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KCanvas
