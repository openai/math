module
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Border
import OAI.NumberTheory.BSD.RADCOM.Region.Tangent
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Auxiliary region API for flow

Rank-one updates of capacity and tangent inverse. Joint directional derivative. Slope support.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type} {I C W : HMat ι} {x : QCol ι}

namespace IsCost

variable [RegionTheory]

/-- Rank-one update of capacity in terms of tangent inverse.
No independence hypothesis needed. -/
theorem capacity_cov (h : I.IsCost C) (hp : 0 < I.capacity C W)
    (hx : x.ColLE I.mat) (t : ℝ) :
    I.capacity C (W + t • x.cov) =
      I.capacity C W * max (1 + t * (I.tinv C W).quad x) 0 := by
  have hx' : x.adj.RowLE I.mat := by simpa using hx.adj
  rw [← QMat.sq_adj]
  by_cases ha : x.adj.RowLE C.mat
  · have hq := h.tinv_quad_pos hp hx'
    rw [QMat.adj_adj] at hq
    have hn := quad_nonneg (h.tinv_nonneg hp) x
    have hz : (I.tinv C W).quad x = 0 :=
      le_antisymm (le_of_not_gt fun hpos => hq.mp hpos ha) hn
    rw [h.capacity_ray_const W ha, hz]
    simp
  · rw [h.capacity_ray_of_pos hp hx' ha, h.capacity_slope hp hx' ha,
      QMat.adj_adj, mul_max_of_nonneg _ _ hp.le, mul_zero]
    congr 1
    ring

theorem capacity_cov_pos_iff (h : I.IsCost C) (hp : 0 < I.capacity C W)
    (hx : x.ColLE I.mat) {t : ℝ} :
    0 < I.capacity C (W + t • x.cov) ↔
      0 < 1 + t * (I.tinv C W).quad x := by
  rw [h.capacity_cov hp hx, mul_pos_iff_of_pos_left hp, lt_max_iff]
  simp

theorem capacity_cov_of_pos (h : I.IsCost C) (hp : 0 < I.capacity C W)
    (hx : x.ColLE I.mat) {t : ℝ} (hp' : 0 < I.capacity C (W + t • x.cov)) :
    I.capacity C (W + t • x.cov) =
      I.capacity C W * (1 + t * (I.tinv C W).quad x) := by
  rw [h.capacity_cov hp hx, max_eq_left ((h.capacity_cov_pos_iff hp hx).mp hp').le]

omit [RegionTheory] in
private theorem invUpdate {A B : HMat ι} {t : ℝ}
    (h : A.mat - B.mat = A.mat * (t • x.cov).mat * B.mat)
    (hp : 0 < 1 + t * A.quad x) :
    B = A - (t / (1 + t * A.quad x)) • (A.mat * x).cov := by
  have e : A.mat * x = (1 + t * A.quad x) • (B.mat * x) := by
    hmat [h, A.pull_col x]
  hmat [h, e, hp]

/-- Rank-one update of tangent inverse. -/
theorem tinv_cov (h : I.IsCost C) (hp : 0 < I.capacity C W)
    (hx : x.ColLE I.mat) {t : ℝ} (hp' : 0 < I.capacity C (W + t • x.cov)) :
    I.tinv C (W + t • x.cov) =
      I.tinv C W - (t / (1 + t * (I.tinv C W).quad x)) • ((I.tinv C W).mat * x).cov := by
  apply invUpdate _ ((h.capacity_cov_pos_iff hp hx).mp hp')
  rw [h.tinv_resolvent hp hp', mat_add, add_sub_cancel_left]

theorem tstrict_tinv (h : I.IsCost C) (hp : 0 < I.capacity C W) :
    I.TStrict C (I.tinv C W) := by
  rw [h.tstrict_iff_quad (h.tinv_rowLE W)]
  intro x hx hi
  refine (quad_nonneg (h.tinv_nonneg hp) x).lt_of_ne ?_
  intro hz
  have ek := (quad_eq_zero (h.tinv_nonneg hp)).mp hz.symm
  have ep : I.tproj C * x = 0 := by
    qmat [ek, h.tinv_mul hp, I.adj_tproj C]
  have ei := tproj_mul_same I hx
  rw [ep, QMat.mul_zero] at ei
  exact hi.ne' ((quad_eq_zero h.ref_nonneg).mpr ei.symm)

theorem capacity_tinv_pos (h : I.IsCost C) (hp : 0 < I.capacity C W) :
    0 < I.capacity C (I.tinv C W) :=
  h.capacity_pos_of_tstrict (h.tstrict_tinv hp)

open Filter Topology

/-- Joint one-sided derivative. Uses the same Lipschitz argument as
`Jet.joint` in `Post.Mixed`. -/
theorem tendsto_capacity_joint (h : I.IsCost C) (hp : 0 < I.capacity C W)
    {α : Type*} {l : Filter α} {t : α → ℝ} {X : α → HMat ι} {P : HMat ι}
    (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 P)) :
    Tendsto (fun a => (I.capacity C (W + t a • X a) - I.capacity C W) / t a) l
      (𝓝 (I.capacity C W * ((I.tinv C W).mat * P.mat).tr)) := by
  have line : HasDerivAt (fun t : ℝ => W + t • P) P 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const P).const_add W
  have start := (h.hasDerivAt_capacity (by simpa using hp) line).tendsto_slope_zero_right
  simp only [add_zero, zero_add, zero_smul, smul_eq_mul, ← div_eq_inv_mul] at start
  apply (start.comp ht).congr_dist
  obtain ⟨K, hK⟩ := h.lipschitz_capacity
    (Metric.isBounded_ball (x := W) (r := 1))
  have endpt {Q : α → HMat ι} (hq : Tendsto Q l (𝓝 P)) :
      ∀ᶠ a in l, W + t a • Q a ∈ Metric.ball W 1 := by
    have c := ((tendsto_nhdsWithin_iff.mp ht).1.smul hq).const_add W
    rw [zero_smul, add_zero] at c
    exact c (Metric.ball_mem_nhds W one_pos)
  have dst : Tendsto (fun a => K * dist P (X a)) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := P)).dist hx).const_mul (K:ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ dst
  have pos : ∀ᶠ a in l, 0 < t a := (tendsto_nhdsWithin_iff.mp ht).2
  filter_upwards [pos, endpt tendsto_const_nhds, endpt hx] with a ta pa xa
  have e := hK.dist_le_mul _ pa _ xa
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos ta, mul_comm (t a),
    ← mul_assoc] at e
  rw [Function.comp_apply, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
    abs_div, abs_of_pos ta]
  exact (div_le_iff₀ ta).mpr e

end IsCost
end OAI.NumberTheory.BSD.RADCOM.HMat

namespace OAI.NumberTheory.BSD.RADCOM.C05

theorem Kinds.Valid.tinv {k : Kinds} {s : Finset ℕ} {rw : Bool} {C W : HMat ℕ}
    (hw : k.Valid s rw W) (hc : k.Valid s rw C)
    (hcost : (HMat.diagId s).IsCost C) :
    k.Valid s rw ((HMat.diagId s).tinv C W) := by
  have hi : k.Valid s rw (.diagId s) := .diagId
  exact ⟨⟨QMat.colLE_diagId.mp (hcost.tinv_colLE W),
    QMat.rowLE_diagId.mp (hcost.tinv_rowLE W)⟩,
    HMat.Graded.tinv hi.width hc.width hw.width⟩

namespace Post

theorem Border.Valid.slope {C : Sheet} {k : Kinds} {s p : Finset ℕ} {B : Border}
    (h : B.Valid k s p) {l : Lane C} (hl : l.Support k s) :
    k.Valid p true (B.slope s l) :=
  h.D.sub (h.C.pull ((hl.offset.add h.A).tinv hl.face.kvalid hl.face.kcost))

end Post
end OAI.NumberTheory.BSD.RADCOM.C05
