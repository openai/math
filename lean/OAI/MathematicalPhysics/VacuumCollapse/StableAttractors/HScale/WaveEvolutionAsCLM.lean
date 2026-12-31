module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore

/-!
# Ambient map as bundled continuous linear map
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

set_option autoImplicit false

variable {E F : Type}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Total version of `Op.clm`. -/
def asCLM (S : HScale E) (s : ℝ) (T : HScale F) (t : ℝ) (f : E → F) :
    S.Space s →L[ℂ] T.Space t :=
  Classical.epsilon fun L => ∀ x, (L x).val = f x.val

namespace Op
variable {S : HScale E} {T : HScale F} {s t C : ℝ} {f : E → F}
variable (h : S.Op s T t f C)
include h

theorem asCLM_val (x : S.Space s) : (S.asCLM s T t f x).val = f x.val :=
  Classical.epsilon_spec (p := fun L : S.Space s →L[ℂ] T.Space t =>
    ∀ x, (L x).val = f x.val) ⟨h.clm, h.clm_val⟩ x

theorem asCLM_eq : S.asCLM s T t f = h.clm :=
  ContinuousLinearMap.ext fun x => Space.ext (h.asCLM_val x)

theorem norm_asCLM_le : ‖S.asCLM s T t f‖ ≤ C := by
  rw [h.asCLM_eq]
  exact h.norm_clm_le

end Op

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
