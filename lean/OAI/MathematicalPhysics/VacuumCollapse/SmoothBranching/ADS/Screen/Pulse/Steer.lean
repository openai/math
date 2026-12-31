module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasFoundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllSSOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Steering

Moving between station axes and lab axes on the sphere of directions,
including the axial rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Steer

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK
open scoped Matrix

variable [Zoom]

def steer (Q : KMat 3 3) (n : KS2) : KS2 :=
  KSph.toSph (Q *ᵥ n.1)

theorem ksp_rot (z : K) (x : KV 4) :
    ksp (rot z x) = turntable z *ᵥ ksp x := by
  ext i
  fin_cases i <;>
    simp [rot, ksp, vec4, turntable, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

theorem turn_val (z : K) (n) : (turn z n).1 = turntable z *ᵥ n.1 := by
  change ksp (rot _ _) = _
  rw [ksp_rot, ksp_ktx]

theorem rot_ray (z t r : K) (n : KS2) :
    rot z (ktx t (r • n.1)) = ktx t (r • (turn z n).1) := by
  conv_lhs => rw [← ktx_ksp (rot _ _), ksp_rot, ksp_ktx]
  rw [turn_val, Matrix.mulVec_smul]
  rfl

theorem yaw_one (z : K) (n) : yaw 1 z n = turn z n := by
  apply Subtype.ext
  rw [Yaw.val (by simp), Matrix.transpose_one, mul_one, one_mul, turn_val]

variable {Q : KMat 3 3} {p : ℝ}

theorem ortho_t (ho : Qᵀ * Q = 1) : Qᵀᵀ * Qᵀ = 1 := by
  rw [Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp ho

section

variable (ho : Qᵀ * Q = 1)
include ho

theorem val (n) : (steer Q n).1 = Q *ᵥ n.1 :=
  congrArg Subtype.val (KSph.toSph_val_self (n := 2) ⟨_, Yaw.dot_one ho n⟩)

theorem neg (n) : steer Q (-n) = -steer Q n := by
  apply Subtype.ext
  change _ = -(steer Q n).1
  rw [val ho, val ho, ← Matrix.mulVec_neg]
  rfl

theorem undo (n) : steer Qᵀ (steer Q n) = n := by
  apply Subtype.ext
  rw [val (ortho_t ho), val ho, Matrix.mulVec_mulVec, ho, Matrix.one_mulVec]

theorem redo (n) : steer Q (steer Qᵀ n) = n := by
  simpa only [Matrix.transpose_transpose] using undo (ortho_t ho) n

theorem yaw_steer (z n) :
    yaw Q z (steer Q n) = steer Q (turn z n) := by
  apply Subtype.ext
  rw [Yaw.val ho, val ho, val ho, turn_val, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, mul_assoc, ho, mul_one]

theorem steer_yaw (z n) :
    steer Qᵀ (yaw Q z n) = turn z (steer Qᵀ n) := by
  conv_lhs => rw [← redo ho n, yaw_steer ho, undo ho]

theorem lifts : Lifts (steer Q) := by
  apply liftsOn_ksph_iff.mpr
  simp_rw [val ho]
  exact (LiftsOn.const _).mulVec LiftsOn.id.ksph_val

theorem arc {n : K → KS2} (h : Arc n) : Arc (fun t => steer Q (n t)) := by
  rw [KSph.arc_iff]
  simp_rw [val ho]
  exact (Arc.const Q).bilinear h.ksph_val (Matrix.mulVecBilin K K)

theorem hol {U} : Hol (steer Q) U :=
  fun _ h _ => arc ho h

theorem ball [KmanTheory] (n) :
    Set.MapsTo (steer Q) (kBall p n) (kBall p (steer Q n)) := by
  intro m hm
  change High p ((steer Q m).1 - _)
  rw [val ho, val ho, ← Matrix.mulVec_sub]
  zprice [Yaw.price ho, (show High _ _ from hm)]

end

theorem turn_eq (z n) : turn z n = steer (turntable z) n := by
  apply Subtype.ext
  rw [val (Yaw.turn_ortho z), turn_val]

theorem hol_turn_fixed (z) {U} : Hol (turn z) U := by
  rw [funext (turn_eq z)]
  exact hol (Yaw.turn_ortho z)

theorem turn_move [KmanTheory] (z n) :
    Set.MapsTo (turn z) (kBall p n) (kBall p (turn z n)) := by
  rw [funext (turn_eq z)]
  exact ball (Yaw.turn_ortho z) n

variable [ElemTheory]

theorem hol_turn (hp : 0 ≤ p) (n) :
    Hol (fun z => turn z n) (kBall p 0) := by
  simp_rw [← yaw_one]
  intro z hz hm
  apply Yaw.arc (by simp) hz _ (show Arc (fun _ => n.1) from .const _)
  intro t ht
  have : z t ∈ kBall 0 (z 0) := kBall_anti hp (by rw [kBall_eq (hm zero_mem_delta)]; exact hm ht)
  exact High.price this

theorem turn_ball [KmanTheory] [ArcTheory] (hp : 0 ≤ p) (n) :
    Set.MapsTo (fun z => turn z n) (kBall p 0) (kBall p n) := by
  intro z hz
  have ho : (1 : KMat 3 3)ᵀ * 1 = 1 := by simp
  have h := Yaw.ball ho hp hz (show n ∈ kBall p n from mem_kBall)
  rwa [Yaw.zero ho, yaw_one] at h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Steer
