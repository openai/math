module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Fly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Vertical generators
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {g : V 4 → Mat 4 4} {z : V 4}

lemma normal_of_bil {w : V 4} (hd : (g z).det ≠ 0)
    (h : ∀ v, bil (g z) v w = fderiv ℝ x z v) :
    normal g z = w := by
  have e : (fun i => pd i x z) = g z *ᵥ w := by
    ext i
    rw [pd, ← h, bil, single_dotProduct, one_mul]
  rw [normal, e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

lemma gen_vertical (h : normal g z = tx 1 0) : gen g z = tx 1 0 := by
  rw [gen, h, tx_zero, inv_one, one_smul]

namespace Air
variable {k M : ℕ} {J : Set ℝ} (h : Air k M g J)
  (hv : ∀ z : V 4, z 0 ∈ J → x z = 0 → gen g z = tx 1 0)
  {s t : ℝ} {n : V 3}
include h hv

omit h in
lemma wind_vertical (ht : t ∈ J) (hn : n ≠ 0) : wind g (t, n) = 0 := by
  have e := x_polar t zero_lt_two (rad_dir hn)
  dsimp only [wind]
  rw [hv _ ht e, tx_single_zero, ← pd, pd_zero_ang (e.trans_lt zero_lt_two), smul_zero]

lemma fly_vertical (hs : s ∈ J) (ht : t ∈ J) (n : V 3) :
    fly g s t n = n := by
  obtain rfl | hn := eq_or_ne n 0
  · exact fly_zero ..
  refine h.fly_eq (F := fun _ => n) h.interval.isPreconnected (by rfl)
    (fun _ _ => hn) ?_ hs ht
  intro u hu
  rw [wind_vertical hv hu hn]
  exact hasDerivWithinAt_const ..

lemma toFace_vertical (hs : s ∈ J) (ht : t ∈ J) (hn : rad n = 1) :
    toFace g s t n = polar t 0 n := by
  rw [toFace, h.fly_vertical hv hs ht, dir_eq hn]

end Air

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
