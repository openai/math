import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Bound
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMain
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityMain
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldProof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddProof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MeanWidth
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Existence

/-!
# The mirror bound

Unconditional synthesis.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice

theorem mirrorBound : MirrorBound := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.spectralPrice
  have := widLaw_of_rates SpectralPrice.triangle SpectralPrice.flat
  exact @mirrorBound_of _ _ unfold_pages
    (Twist.statement SpectralPrice.copy (Capacity.controlledVectors add_point))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
