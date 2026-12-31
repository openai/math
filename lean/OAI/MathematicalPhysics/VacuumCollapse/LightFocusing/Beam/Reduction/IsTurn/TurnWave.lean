module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.TurnMaxwell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Rotation covariance of waves and Maxwell feedback
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave

open SmoothBranching
open scoped SmoothBranching.PolyFamily
variable {R : Mat 3 3} (h : IsTurn R)
include h

lemma rotate_screen (n w) :
    rotate R (screen n w) = screen (rotate R n) (rotate R w) := by
  simp only [screen, map_sub, map_smul, h.dot_rotate]

lemma rotate_tt (n v) :
    rotate R (tt n v) = tt (rotate R n) (rotate R v) := by
  have e (n v) : tt n v = (2 : ℝ)⁻¹ •
      ((fun i => screen n ((v - long3 n (contract3 n v)) i)) -
        fun i => cross n (cross3 n v i)) := rfl
  have a := rotate_map_sp R (by unfold screen; poly_fam) (h.rotate_screen n)
  have b := rotate_map_sp R (by poly_fam) (h.rotate_cross n)
  rw [e, map_smul, map_sub, a, b, h.rotate_cross3, map_sub, rotate_long3,
    h.rotate_contract3, e]

lemma rotate_polForm (m n v) :
    rotate R (polForm m n v) = polForm (rotate R m) (rotate R n) (rotate R v) := by
  let f := fun x : V 3 => (2 : ℝ)⁻¹ • join 0 x
  have e (x) : rotate R (f x) = f (rotate R x) := by
    simp only [f, map_smul, rotate_join, map_zero]
  have a := rotate_map_sp R (by unfold f; poly_fam) e (tt n v)
  unfold polForm
  rw [h.rotate_pull₁, rotate_join, map_zero, a, h.rotate_tt]

lemma rotate_waveA (m t n v) :
    rotate R (waveA m t n v) = waveA (rotate R m) t (rotate R n) (rotate R v) := by
  have a := rotate_map R (g := fun x => skew x (rotate R (rayInt t n))) (by poly_fam)
    (h := fun x => h.rotate_skew x _) (polForm m n v)
  unfold waveA
  rw [a, h.rotate_polForm]
  simp only [rayInt, map_smul, rotate_join, rotate_real]

lemma rotate_select (n x) :
    rotate R (select n x) = select (rotate R n) (rotate R x) := by
  let f := fun n (x : LorAlg) => x.1 - cross n x.2
  have e (x) : rotate R (f n x) = f (rotate R n) (rotate R x) := by
    simp only [f, map_sub, h.rotate_cross, rotate_lor]
  unfold select
  rw [h.rotate_tt, rotate_map_sp R (by unfold f; poly_fam) e]

lemma rotate_left (m t n x) :
    rotate R (left m t n x) = left (rotate R m) t (rotate R n) (rotate R x) := by
  unfold left readWave
  rw [map_smul, h.rotate_select, ← tail_rotate, h.rotate_pull₁,
    h.rotate_mat4_inv, rotate_join, map_zero]

lemma rotate_horizontal (m : Mat 4 4) (t : ℝ) (n : V 3) :
    rotate R (pull₁ m (t • join 0 n)) = pull₁ (rotate R m) (t • join 0 (rotate R n)) := by
  rw [h.rotate_pull₁, map_smul, rotate_join, map_zero]

lemma rotate_Tfb (m t n s x) :
    rotate R (Tfb m t n s x) = Tfb (rotate R m) t (rotate R n) s (rotate R x) := by
  simp only [Tfb, longCoeff, map_add, map_smul, h.rotate_contract3]
  rw [← rotate_four_zero, ← tail_rotate, h.rotate_pull₁, rotate_join, map_zero,
    ← tail_rotate, h.rotate_pull₁, rotate_join, map_zero, h.rotate_mat4_inv]
  rw [← h.rotate_horizontal, rotate_four_zero, rotate_real]

lemma rotate_traceSkewLift (n τ v) :
    rotate R (traceSkewLift n τ v) = traceSkewLift (rotate R n) τ (rotate R v) := by
  let x : Pol := fun i j => if i == j then 1 else 0
  let f := fun n v z => (τ * (2 : ℝ)⁻¹) • screen n z +
    cross (screen n z) (v - (2 : ℝ)⁻¹ • dot n v • n)
  have e (z) : rotate R (f n v z) = f (rotate R n) (rotate R v) (rotate R z) := by
    simp only [f, map_add, map_smul, map_sub, h.rotate_cross, h.rotate_screen, h.dot_rotate]
  have hx : rotate R x = x := by
    change Matrix.of (rotate R x) = Matrix.of x
    rw [← rotate_of3, show Matrix.of x = 1 by ext; simp [x, Matrix.one_apply],
      rotate_mat3, mul_one, h.right]
  exact (rotate_map_sp R (by unfold f screen; poly_fam) e x).trans (by rw [hx]; rfl)

lemma rotate_sectionC (n p) :
    rotate R (sectionC n p) = sectionC (rotate R n) (rotate R p) := by
  let pair := fun (v w : Pol) => (fun i => (v i,w i) : MaxA)
  have e (v w) : rotate R (pair v w) = pair (rotate R v) (rotate R w) := by
    funext i; rfl
  change rotate R (-cross3 n (pair _ _)) = -cross3 _ (pair _ _)
  rw [map_neg, h.rotate_cross3, e]
  simp only [h.rotate_traceSkewLift, rotate_prod, tail_rotate, rotate_four_zero, rotate_real]

lemma rotate_Cfb (m t n p) :
    rotate R (Cfb m t n p) = Cfb (rotate R m) t (rotate R n) (rotate R p) := by
  unfold Cfb
  rw [h.rotate_pull₁, rotate_join, map_zero, h.rotate_sectionC, map_smul, h.det_rotate_mat4,
    ← h.rotate_row_inv, rotate_four_zero, rotate_real]

lemma rotate_kin (m k a) :
    rotate R (kin m k a) = kin (rotate R m) (rotate R k) (rotate R a) := by
  unfold kin
  rw [h.rotate_hWedge, rotate_colegs, h.rotate_wedgeK]

lemma rotate_Afb (m t n s p) :
    rotate R (Afb m t n s p) = Afb (rotate R m) t (rotate R n) s (rotate R p) := by
  unfold Afb
  rw [h.rotate_EA, h.rotate_kin, h.rotate_Cfb, rotate_join, rotate_real, ← tail_rotate,
    h.rotate_horizontal]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn
