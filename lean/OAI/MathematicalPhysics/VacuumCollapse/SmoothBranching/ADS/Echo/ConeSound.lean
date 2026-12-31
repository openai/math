module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKDefs

/-!
# Weak sine on the doubled cylinder

The inputs can jump at the equator; the outputs sew continuously.
Both inputs and outputs are presented on (closed) half cylinders.
The - side uses antipodal points (not time-reversed).

See the scalar sine primitive and `Echo.Cone` for the two sides of
this interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

def probe (f g : KESU → KC) (t : K) (φ : KS3 → KC) : KC :=
  ∫ᶻ q, f (t,q) * φ q + g (t,q) * φ (-q) ∂kHalf3

structure Sound (bp bm vp vm : KESU → KC) : Prop where
  plus : SmoothZ bp KESU.half
  minus : SmoothZ bm KESU.half
  vplus : SmoothZ vp KESU.half
  vminus : SmoothZ vm KESU.half
  seam (t q) : KS3.z q = 0 → vp (t,q) = vm (t,-q)
  weak (t φ) : SmoothZ φ Set.univ →
    probe vp vm t φ = (2 * K.pi)⁻¹ • ∫ᶻ s in 0..2*K.pi,
      KC.phase (-2*s) * probe bp bm (t-s) (KS3.sine s φ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
