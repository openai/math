module

public import OAI.NumberTheory.ShaFiniteness.Flags.Simple

/-!
# Integrability of Lipschitz layers
-/

public section
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open scoped NNReal

namespace OAI.NumberTheory.ShaFiniteness

variable {X : Type*} [Flags X] [CutTheory X] {C : ℝ≥0} {f : Obj X → ℝ}

theorem integrable_layer_lipschitz (hf : LipschitzWith C f) (hb : f ⊥ = 0)
    (x : X) : Integrable (layer f x) := by
  rw [funext (layer_eq hb x)]
  apply ((integrable_dist_cut x 0).const_mul (C : ℝ)).mono'
  · exact ((hf.continuous.comp_stronglyMeasurable (measurable_cut x)).sub
      (hf.continuous.comp_stronglyMeasurable (measurable_cut 0))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by
      rw [← dist_eq_norm]
      exact hf.dist_le_mul _ _)

end OAI.NumberTheory.ShaFiniteness
