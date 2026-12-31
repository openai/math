module

public import OAI.Geometry.Langlands.Belt.Spectra
public import OAI.NumberTheory.Langlands.Velocity
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Directional velocities in affine families
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.Belt

open NumberTheory.Langlands

open scoped Ac
open EBT Finish

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}


omit [VelocityKit] in
/-- The CAT(0) result applied to a cell. -/
theorem cell_cat (L : LForm P) : CAT0 L.Cell := by exact BT.cat _

attribute [local instance] cell_cat

namespace Affine
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {L : LForm P} {M : LForm Q}
variable {f : E → L.Cell} {g : E → M.Cell} (hf : Affine f) (hg : Affine g)

/-- The velocity in each direction. Distances come from the given affine family. -/
def spectra (hf : Affine f) : Spectra E (Sb P) where
  atVec v := L.velocity.symm (pole f v)
  affine := hf.transfer (fun v w ↦ by rw [IsometryEquiv.dist_eq, hf.dist_pole])
  pointed := by rw [hf.pole_zero, ← L.velocity_zero, IsometryEquiv.symm_apply_apply]

abbrev vector (hf : Affine f) : E → Score2 (Sb P) :=
  hf.spectra.atVec

abbrev meter (hf : Affine f) : E → Meter (Sb P) ℝ :=
  hf.spectra.meter

theorem score_meter (v : E) : (hf.meter v).score = (hf.vector v).toScore :=
  hf.spectra.score_meter _

theorem negScore_meter (v : E) : (hf.meter v).negScore = (hf.vector (-v)).toScore :=
  hf.spectra.negScore_meter _

theorem ray (v x : E) {t : ℝ} (ht : 0 ≤ t) :
    (L.velocity (hf.vector v)).ray (f x) t = f (x + t • v) := by
  rw [← hf.pole_ray x v ht]
  simp [vector, spectra]

theorem advance (v x : E) {t : ℝ} (ht : 0 ≤ t) :
    CForm.advance (f x).val ((hf.vector v).scale t) = (f (x + t • v)).val := by
  rw [← hf.ray v x ht, L.velocity_ray_val]

end Affine

end OAI.Geometry.Langlands.Belt
