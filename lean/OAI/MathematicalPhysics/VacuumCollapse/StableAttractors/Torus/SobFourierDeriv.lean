module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCompactDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import Mathlib.Analysis.Calculus.Deriv.Mul

-- internal

/-!
# Derivative of a Fourier coefficient

First-order, no differentiability required in space (`hasDerivAt_fc`).
Also a slicing consequence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

open Extensions

variable {d : ℕ}

public lemma hasDerivAt_fc {U : Set ℝ} {t : ℝ} (ht : U ∈ 𝓝 t) {f g : ℝ → X d → ℂ}
    (hf : ∀ r ∈ U, Continuous (f r))
    (hg : ∀ r ∈ U, ∀ y, ContinuousAt (Function.uncurry g) (r, y))
    (hd : ∀ r ∈ U, ∀ y, HasDerivAt (fun s => f s y) (g r y) r) (k : Z d) :
    HasDerivAt (fun s => fc (f s) k) (fc (g t) k) t := /-impl-/ by
  have ae := (ae_cube d).mono fun _ h => subset_closure h
  have w := continuous_wave_right (-lat k)
  unfold fc
  rw [← Measure.restrict_eq_self_of_ae_mem ae]
  exact hasDerivAt_setIntegral_compact (isBounded_cube d).isCompact_closure ht
    (g := fun r y => wave (-lat k) y * g r y)
    (fun r hr => (w.mul (hf r hr)).continuousOn)
    (fun ⟨r, y⟩ h =>
      ((w.comp continuous_snd).continuousAt.mul (hg r h.1 y)).continuousWithinAt)
    (fun r hr y _ => (hd r hr y).const_mul _)

public lemma hasDerivAt_fc_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X (d+1) → E} (hf : Differentiable ℝ f) (hg : Continuous (pd 0 f))
    (L : E →L[ℝ] ℂ) (k : Z d) (t : ℝ) :
    HasDerivAt (fun s => fc (fun y => L (f (X.cons s y))) k)
      (fc (fun y => L (pd 0 f (X.cons t y))) k) t := /-impl-/ by
  refine hasDerivAt_fc univ_mem (g := fun r y => L (pd 0 f (X.cons r y))) ?_ ?_ ?_ k
  · exact fun r _ => (L.continuous.comp hf.continuous).comp
      (X.continuous_cons.comp (continuous_const.prodMk continuous_id))
  · exact fun _ _ _ => ((L.continuous.comp hg).comp X.continuous_cons).continuousAt
  · exact fun r _ y => L.hasFDerivAt.comp_hasDerivAt _ (hf (X.cons r y)).along_time

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
