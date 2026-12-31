module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Turns
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.AxisOps

/-!
# Orthogonal action in the chosen fiber coordinates

The evolution state and slot bundles use `Axis` to arrange the
components and `Turns` to handle changes of frame. `Body` asks
that transposing a frame map transposes the fiber action matrix.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE Axis

class Body (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E] [Turns E] : Prop where
  ip_rotate (R : Mat 3 3) (x y : E) : ip (rotate R x) y = ip x (rotate Rᵀ y)

export Body (ip_rotate)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axis F]

lemma ip_comm (x y : E) : ip x y = ip y x := dotProduct_comm _ _

lemma ip_unitV (x : E) (i) : ip x (unitV i) = coords x i := by
  classical
  simp [ip, coords_unitV]

lemma ip_smul (x y : E) (c : ℝ) : ip (c • x) y = c * ip x y := by
  rw [ip, map_smul, smul_dotProduct]; rfl

lemma ip_sum {ι : Type} [Fintype ι] (f : ι → E) (y : E) :
    ip (∑ i, f i) y = ∑ i, ip (f i) y := by
  simp only [ip, map_sum, sum_dotProduct]

variable [Turns E] [Turns F] [Body E] [Body F]

lemma transpose_rotate (R : Mat 3 3) :
    (mtxR (E := E) (rotate R))ᵀ = mtxR (rotate Rᵀ) := by
  ext i j
  change coords (rotate R (unitV i)) j = coords (rotate Rᵀ (unitV j)) i
  rw [← ip_unitV, ip_rotate, ip_comm, ip_unitV]

instance : Body ℝ := ⟨fun _ _ _ => rfl⟩

instance : Body (E × F) where
  ip_rotate R x y := by rw [ip_prod, ip_prod]; exact congrArg₂ _ (ip_rotate ..) (ip_rotate ..)

private lemma tensor_ip {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ)
    (R : Mat 3 3) (x y : ι → E) :
    (∑ i, ip (∑ j, A i j • rotate R (x j)) (y i)) =
      ∑ j, ip (x j) (∑ i, A i j • rotate Rᵀ (y i)) := by
  simp_rw [ip_sum, ip_smul, ip_rotate, ip_comm (x _)]; rw [Finset.sum_comm]
  simp_rw [ip_sum, ip_smul]

instance : Body (Sp3 E) where
  ip_rotate R x y := by
    simp only [ip_pi, rotate_three, sum3_eq]
    exact tensor_ip _ _ _ _

instance : Body (Frm E) where
  ip_rotate R x y := by
    simp only [ip_pi, rotate_four, sum4_eq, block_transpose]
    exact tensor_ip _ _ _ _

instance : Body LorAlg := inferInstanceAs (Body (V 3 × V 3))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
