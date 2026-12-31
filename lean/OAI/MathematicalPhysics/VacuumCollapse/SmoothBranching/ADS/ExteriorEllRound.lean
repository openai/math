module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Round screen coordinates

The chart from round screen coordinates to original coordinates is
`roundToRaw height`. `height n` is the deviation in radius at the
screen (i.e., at round radius 3). It will be small and regular.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Ax

def roundCut (r : ℝ) : ℝ :=
  Real.smoothTransition (10*r - 27) * Real.smoothTransition (37 - 10*r)

def roundToRaw (height : V 3 → ℝ) (p : V 4) : V 4 :=
  p + (roundCut (srad p) * height ((srad p)⁻¹ • sp p)) • dr p

def rawToRound (height : V 3 → ℝ) : V 4 → V 4 :=
  Function.invFun (roundToRaw height)

end Ax

namespace AxK

open ZoomCalc

variable [Zoom]

def roundCut (r : K) : K :=
  K.smoothTransition (10*r - 27) * K.smoothTransition (37 - 10*r)

def roundToRaw (height : KV 3 → K) (p : KV 4) : KV 4 :=
  p + (roundCut (srad p) * height (sdir p)) • dr p

def rawToRound (height : KV 3 → K) : KV 4 → KV 4 :=
  Function.invFun (roundToRaw height)

def heightDom : Set (KV 3) :=
  {n | High 0 (n ⬝ᵥ n - 1)}

/-- Sufficient regularity for the round screen coordinate change on
the scale with price w. The height function is specified not just on
the unit sphere but in a neighbourhood. -/
structure Height (w : ℝ) (height : KV 3 → K) : Prop where
  width : 0 ≤ w
  lifts : LiftsOn height heightDom
  hol : ∀ n ∈ heightDom, Hol height (disc w n)
  high : ∀ n ∈ heightDom, High 0 (height n)
  high_dif : ∀ n ∈ heightDom, ∀ v, Price 0 v → High 0 (difZ height n v)

end AxK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
