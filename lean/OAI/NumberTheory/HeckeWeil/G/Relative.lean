module
public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Relative Gaussian law
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR ProbabilityTheory

/-- Centered Gaussian relative displacement. -/
def RelativeGaussian {X : Type*} [WBT X] (x y : X) : Prop :=
  ∀ s, call x y s =
    ∫ t, max (t - s) 0 ∂gaussianReal 0 (Real.toNNReal (dist x y ^ 2))

end OAI.NumberTheory.HeckeWeil.G
