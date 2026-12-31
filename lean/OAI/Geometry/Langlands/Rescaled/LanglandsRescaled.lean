module

public import OAI.NumberTheory.Langlands.PosReal
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Equiv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Metric rescaling

See also `OAI.Geometry.Langlands.Rescaled.CAT0Rescaled` and
`OAI.Geometry.Langlands.Rescaled.BTRescaled`.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands

/-- For `c > 0`, `Rescaled c X` is `X` with metric multiplied by `c`. -/
@[ext]
structure Rescaled (c : PosReal) (X : Type*) where
  val : X

namespace Rescaled

variable {c : PosReal} {X : Type*}

lemma val_injective : Function.Injective (val : Rescaled c X → X) := fun _ _ => Rescaled.ext

def equiv : Rescaled c X ≃ X where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [Zero X] : Zero (Rescaled c X) := ⟨⟨0⟩⟩

@[simp] lemma val_zero [Zero X] : (0 : Rescaled c X).val = 0 := rfl

variable [MetricSpace X]

instance : MetricSpace (Rescaled c X) where
  dist x y := c * dist x.val y.val
  dist_self x := by rw [dist_self, mul_zero]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle ..) c.property.le
  eq_of_dist_eq_zero h :=
    val_injective (dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left c.property.ne'))

@[simp] lemma dist_eq (x y : Rescaled c X) : dist x y = c * dist x.val y.val := rfl

lemma uniformContinuous_mk : UniformContinuous (mk : X → Rescaled c X) := by
  apply LipschitzWith.uniformContinuous (K := ⟨c, c.property.le⟩)
  exact LipschitzWith.of_dist_le_mul fun _ _ => le_rfl

lemma uniformContinuous_val : UniformContinuous (val : Rescaled c X → X) := by
  apply LipschitzWith.uniformContinuous (K := ⟨(c : ℝ)⁻¹, inv_nonneg.mpr c.property.le⟩)
  exact LipschitzWith.of_dist_le_mul fun _ _ => (inv_mul_cancel_left₀ c.property.ne' _).ge

/-- Change units back. -/
def uniformEquiv : Rescaled c X ≃ᵤ X where
  toEquiv := equiv
  uniformContinuous_toFun := uniformContinuous_val
  uniformContinuous_invFun := uniformContinuous_mk

instance [CompleteSpace X] : CompleteSpace (Rescaled c X) :=
  uniformEquiv.completeSpace_iff.mpr inferInstance

end Rescaled

end OAI.Geometry.Langlands
