module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Step
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Null-frame linear algebra

Frame components, representatives of screen vectors in the slice
plane, and Ricci as the trace of the screen curvature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

variable {F g : Mat 4 4}

/-- Exchange of the two null directions in the frame indexing set. -/
def dual (i : Fin 4) : Fin 4 :=
  if i = 0 then 1 else if i = 1 then 0 else i

lemma dual_zero : dual 0 = 1 := rfl
lemma dual_one : dual 1 = 0 := rfl

lemma dual_dual (i : Fin 4) : dual (dual i) = i := by
  by_cases h : i = 0
  · rw [h, dual_zero, dual_one]
  by_cases h' : i = 1
  · rw [h', dual_one, dual_zero]
  simp only [dual, ite_eq_right h, ite_eq_right h']

/-- Screen indices in frame. -/
abbrev idx (i : Fin 2) : Fin 4 := i.succ.succ

lemma idx_inj (i j : Fin 2) : (idx i = idx j) ↔ i = j := by
  simp only [idx, Fin.succ_inj]

lemma idx_zero (i : Fin 2) : idx i ≠ 0 := Fin.succ_ne_zero _
lemma idx_one (i : Fin 2) : idx i ≠ 1 :=
  fun e => i.succ_ne_zero (Fin.succ_inj.mp e)

lemma dual_idx (i : Fin 2) : dual (idx i) = idx i := by
  rw [dual, ite_eq_right (idx_zero i), ite_eq_right (idx_one i)]

lemma gram_apply (i j) : gram i j = if dual i = j then 1 else 0 := by
  unfold gram dual
  rw [Matrix.of_apply]
  split
  · exact if_congr eq_comm rfl rfl
  split
  · exact if_congr eq_comm rfl rfl
  · rfl

lemma gram_mul (H : Mat 4 4) (i j) : (gram * H) i j = H (dual i) j := by
  simp only [Matrix.mul_apply, gram_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

lemma gram_gram : gram * gram = 1 := by
  ext i j; rw [gram_mul, gram_apply, dual_dual, Matrix.one_apply]

lemma gram_mulVec (v : X) (i) : (gram *ᵥ v) i = v (dual i) := by
  simp only [Matrix.mulVec, dotProduct, gram_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma four_sum {E : Type*} [AddCommMonoid E] (f : Fin 4 → E) :
    ∑ i, f i = f 0 + f 1 + ∑ j, f (idx j) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

section
variable {m n p : ℕ}

lemma act (A : Mat m n) (v : V n) : A *ᵥ v = ∑ i, v i • A.col i := by
  funext j
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma mul_col (A : Mat m n) (B : Mat n p) (i) : (A * B).col i = A *ᵥ B.col i := rfl

end

lemma sliced_null (hg : Sliced g) {v : X} (hv : v ≠ 0) (h : bil g v v = 0) :
    v 0 ≠ 0 :=
  fun e => (hg.bil_pos e hv).ne' h

namespace IsFrame

lemma pair (h : IsFrame g F) (i j) :
    bil g (F.col i) (F.col j) = if dual i = j then 1 else 0 := by
  rw [← pull_apply, h, gram_apply]

lemma col_ne (h : IsFrame g F) (i) : F.col i ≠ 0 := by
  intro e
  have q := h.pair i (dual i)
  rw [e, bil_zero_left, ite_eq_left rfl] at q
  exact zero_ne_one q

lemma null (h : IsFrame g F) : bil g (F.col 0) (F.col 0) = 0 := by
  rw [h.pair, dual_zero, ite_eq_right one_ne_zero]

lemma ne (h : IsFrame g F) (hg : Sliced g) : F 0 0 ≠ 0 :=
  sliced_null hg (v := F.col 0) (h.col_ne _) h.null

lemma null_axis (h : IsFrame g F) (j) : bil g (F.col 0) (axis F j) = 0 := by
  rw [axis, h.pair, dual_zero, ite_eq_right (idx_one j).symm]

lemma axis_null (h : IsFrame g F) (i) : bil g (axis F i) (F.col 0) = 0 := by
  rw [axis, h.pair, dual_idx, ite_eq_right (idx_zero i)]

lemma axis_axis (h : IsFrame g F) (i j) :
    bil g (axis F i) (axis F j) = if i = j then 1 else 0 := by
  rw [axis, axis, h.pair, dual_idx]
  exact if_congr (idx_inj i j) rfl rfl

private lemma left (h : IsFrame g F) : gram * (Fᵀ * g) * F = 1 := by
  rw [mul_assoc, show Fᵀ * g * F = gram from h, gram_gram]

lemma inv (h : IsFrame g F) : F⁻¹ = gram * (Fᵀ * g) :=
  Matrix.inv_eq_left_inv h.left

lemma inv_mul (h : IsFrame g F) : F⁻¹ * F = 1 := by rw [h.inv, h.left]

lemma mul_inv (h : IsFrame g F) : F * F⁻¹ = 1 :=
  mul_eq_one_comm.mp h.inv_mul

lemma det (h : IsFrame g F) : F.det ≠ 0 := by
  intro e
  have q := congrArg Matrix.det h.mul_inv
  rw [Matrix.det_mul, e, zero_mul, Matrix.det_one] at q
  exact zero_ne_one q

lemma coord (h : IsFrame g F) (v : X) (i) :
    (F⁻¹ *ᵥ v) i = bil g (F.col (dual i)) v := by
  rw [h.inv, ← Matrix.mulVec_mulVec, gram_mulVec, ← Matrix.mulVec_mulVec]
  rfl

lemma expand (h : IsFrame g F) (v : X) :
    v = ∑ i, bil g (F.col (dual i)) v • F.col i := by
  simp only [← h.coord, ← act, Matrix.mulVec_mulVec, h.mul_inv, Matrix.one_mulVec]

lemma decomp (h : IsFrame g F) {v : X} (hv : bil g (F.col 0) v = 0) :
    v = bil g (F.col 1) v • F.col 0 + ∑ i, bil g (axis F i) v • axis F i := by
  refine (h.expand v).trans ?_
  rw [four_sum, dual_zero, dual_one, hv, zero_smul, add_zero]
  simp only [dual_idx]
  rfl

end IsFrame

/-- Projection onto screen components. -/
def proj (F : Mat 4 4) : Mat 2 4 := Matrix.of fun i j => F⁻¹ (idx i) j

/-- Screen-to-slice representative: when lapse is nonzero, columns
are the unique representatives
modulo the ray tangent of the screen vectors in the constant-time plane. -/
def rep (F : Mat 4 4) : Mat 4 2 :=
  Matrix.of fun k j => axis F j k - axis F j 0 * lapse F * F k 0

lemma rep_col (F j) : (rep F).col j = axis F j - (axis F j 0 * lapse F) • F.col 0 := rfl

namespace IsFrame

lemma project (h : IsFrame g F) (v : X) (i) :
    (proj F *ᵥ v) i = bil g (axis F i) v :=
  (h.coord v (idx i)).trans (by rw [dual_idx]; rfl)

lemma left_inverse (h : IsFrame g F) : proj F * rep F = 1 := by
  ext i j
  change (proj F *ᵥ (rep F).col j) i = _
  rw [h.project, rep_col, bil_sub_right, bil_smul_right, h.axis_axis, h.axis_null,
    mul_zero, sub_zero, Matrix.one_apply]

lemma section_eq (h : IsFrame g F) (hn : F 0 0 ≠ 0)
    {v : X} (hv : bil g (F.col 0) v = 0) (hz : v 0 = 0) :
    v = rep F *ᵥ (proj F *ᵥ v) := by
  have e := h.decomp hv
  have t := congrFun e 0
  rw [hz, Pi.add_apply, Finset.sum_apply] at t
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at t
  refine e.trans ?_
  rw [act]
  simp only [h.project, rep_col, smul_sub, smul_smul, ← mul_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_smul, ← Finset.sum_mul]
  rw [eq_neg_of_add_eq_zero_right t.symm, neg_mul, lapse, mul_assoc,
    mul_inv_cancel₀ hn, mul_one, neg_smul, sub_neg_eq_add, add_comm]

end IsFrame

private lemma IsFrame.contract (h : IsFrame g F) {L : X → X} (hl : IsLinearMap ℝ L) :
    ∑ i, L (Pi.single i 1) i = ∑ j, bil g (F.col (dual j)) (L (F.col j)) := by
  have e (i) : L (Pi.single i 1) i =
      ∑ j, (gᵀ *ᵥ F.col (dual j)) i * L (F.col j) i := by
    rw [h.expand (Pi.single i 1), hl.map_sum, Finset.sum_apply]
    simp only [hl.map_smul, Pi.smul_apply, smul_eq_mul, bil_single_right]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bil, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rfl

variable [CurvatureAPI] {a : G} {x : X} {z : State}
open SmoothBranching.Coord

lemma tidal_symm (ha : IsMetricAt 2 a z.1) : (tidal a z).IsSymm := by
  ext i j
  exact ha.riemannApply_swap _ _ _ _

lemma skip_left (ha : IsMetricAt 2 a x) (v j k) : riemannApply a x v v j k = 0 :=
  eq_zero_of_neg_eq (ha.riemannApply_skew_left v v j k).symm

lemma skip_right (ha : IsMetricAt 2 a x) (u v w) : riemannApply a x u v w w = 0 :=
  eq_zero_of_neg_eq (ha.riemannApply_skew_right u v w w).symm

lemma trace_tidal (ha : IsMetricAt 2 a z.1) (h : Valid a z) :
    (tidal a z).trace = bil (ricci a z.1) (tangent z) (tangent z) := by
  symm
  unfold tangent
  rw [bil_ricci]
  refine (IsFrame.contract h riemannOp_linear2).trans ?_
  simp only [bil_riemannOp]
  rw [four_sum, dual_zero, dual_one, skip_right ha, skip_left ha, add_zero, zero_add]
  simp only [dual_idx]
  rfl

/-- Action of the tidal operator on the screen quotient. -/
lemma tidal_apply (ha : IsMetricAt 2 a z.1) (hz : Valid a z)
    {v : X} (hv : bil (a z.1) (tangent z) v = 0) (i) :
    riemannApply a z.1 (axis z.2 i) (tangent z) v (tangent z) =
      (tidal a z *ᵥ proj z.2 *ᵥ v) i := by
  let L (w) := riemannApply a z.1 (axis z.2 i) (tangent z) w (tangent z)
  have hl : IsLinearMap ℝ L := riemannApply_linear3
  have kl : L (z.2.col 0) = 0 := skip_right ha _ _ _
  have h : IsFrame _ _ := hz
  refine (congrArg L (h.decomp hv)).trans ?_
  rw [hl.map_add, hl.map_smul, kl, smul_zero, zero_add, hl.map_sum]
  change _ = ∑ j, tidal a z i j * (proj z.2 *ᵥ v) j
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hl.map_smul, smul_eq_mul, h.project, mul_comm]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
