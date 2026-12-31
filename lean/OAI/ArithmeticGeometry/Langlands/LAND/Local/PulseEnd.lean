module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Pulse
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call

/-!
# No lost distance; slot rays and ends

Any distance loss would persist along time doubling and horizontal halving,
thanks to Gaussianity of swaps giving the exact limit distance there. However
the radius squared halves each time, a contradiction.
-/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology
open scoped Ac
open Measurements ProbabilityTheory
open scoped NNRat

variable [LMS.RevalueAPI.{0}] [Serre.Available.{0}]
    {I J : Type} {c : Clock I} {V : UFrame J}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    {K : Ribbon C} {hK : Tempered K}
    {R : Arith} [R.Full] {v : R.Place} {e : v.Eval}
    {s : Loom c.U V C e} {p : Pack s}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Ω" => bean c K hK
local notation "F" => Frame.obs c K hK
local notation "q" => Spool.q c.U C

namespace Pulse

open Geometry.Langlands

variable (P : Pulse c K hK p E) (w : Vista V e.system)

private lemma diag (t : ℚ≥0) (y : E) :
    dist (P.L w t t y) (P.R' w t t y) = radius (t+t) y := by
  have hi : MeasureTheory.Integrable id (gaussianReal 0 (2 * varSq t y).toNNReal) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  apply (sq_eq_sq₀ dist_nonneg (radius_nonneg _ _)).mp
  rw [radius_sq, varSq_add, dist_eq_d₂, ← integral_sq_displacement,
    displacement_eq _ _ hi (fun k => (P.call w t y k).symm)]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := (2 * varSq t y).toNNReal)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal,
    Real.coe_toNNReal _ (mul_nonneg (by norm_num) (varSq_nonneg ..))] at h
  simpa [two_mul] using h

lemma radius_val (t : ℚ≥0) (y : E) : dist (P.val w t y) 0 = radius t y := by
  have iter (n : ℕ) : P.loss w t y ≤ √((1/2)^n * varSq t y) := by
    induction n generalizing t y with
    | zero =>
      unfold loss
      rw [radius_sq, pow_zero, one_mul]
      exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
    | succ n ih =>
      refine (P.join_estimate w t t y (P.diag w t y)).2.2.trans ((ih _ _).trans_eq ?_)
      rw [varSq_smul, varSq_add, pow_succ]
      congr 1
      ring
  have lim : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := ge_of_tendsto' ((lim.mul_const _).sqrt) iter
  rw [zero_mul, Real.sqrt_zero, loss, ← not_lt, Real.sqrt_pos, not_lt, sub_nonpos] at h
  exact le_antisymm (P.radius_le w t y) (le_of_sq_le_sq h dist_nonneg)

lemma strong (t : ℚ≥0) (y : E) : (w.row _).Strong (P.x t y) (P.val w t y) := by
  rw [(P.rep w t y).strong_iff, P.radius_val]
  exact P.radius_lim t y

lemma horiz (t : ℚ≥0) (y z : E) :
    dist (P.val w t y) (P.val w t z) = radius t (y - z) :=
  tendsto_nhds_unique ((P.strong w t y).tendsto_dist (P.strong w t z)) (P.horiz_lim t y z)

lemma orth (t t' : ℚ≥0) (y z : E) :
    dist (P.L w t t' y) (P.R' w t t' z) = √(varSq t y + varSq t' z) :=
  tendsto_nhds_unique ((Pack.strong_cyl (P.strong w _ _) _).tendsto_dist
    (Pack.strong_lcyl _ (P.strong w _ _))) (P.orth_lim t t' y z)

lemma orth_self (t t' : ℚ≥0) (y : E) :
    dist (P.L w t t' y) (P.R' w t t' y) = radius (t+t') y := by
  rw [P.orth, radius, varSq_add]

end Pulse

namespace Pack

variable {U : UFrame I} {s : Loom U V C e} (p : Pack s)
    (w : Vista V e.system) {a b : Bean U C}

def cylEnd (x : Tits (w.M (p.row a))) (b : Bean U C) : Tits (w.M (p.row (a * b))) :=
  w.M.actEnd (p.bend a b) (w.M.mulEnd x 0)

def lcylEnd (a : Bean U C) (x : Tits (w.M (p.row b))) : Tits (w.M (p.row (a * b))) :=
  w.M.actEnd (p.spin (Switch.braid s b a)) (p.cylEnd w x a)

end Pack

namespace Pulse

open Probability.Langlands

variable (P : Pulse c K hK p E) (w : Vista V e.system)


omit [LMS.RevalueAPI.{0}] [Serre.Available.{0}] in
private lemma end_dist {X : Type} [MetricSpace X] [CAT0 X] [Zero X]
    {x y : Tits X} {d : ℝ} (h : ∀ r, 0 < r → dist (x.ray 0 r) (y.ray 0 r) = r * d) :
    dist x y = d := by
  refine tendsto_nhds_unique ((x.tracks_ray 0).tendsto (y.tracks_ray 0))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [h r hr, mul_div_cancel_left₀ _ hr.ne']

def tip (t : ℚ≥0) (y : E) := titsEnd (fun r : ℝ => P.val w t (r • y))

def port (t t' : ℚ≥0) (y : E) := p.cylEnd w (P.tip w t y) (Ω t')
def star (t t' : ℚ≥0) (y : E) := p.lcylEnd w (Ω t) (P.tip w t' y)

variable (t t' : ℚ≥0) (y z : E)

lemma tip_ray {r : ℝ} (hr : 0 ≤ r) :
    (P.tip w t y).ray 0 r = P.val w t (r • y) := by
  have h : IsGeoRay (fun r : ℝ => P.val w t (r • y)) := by
    intro a b _ _
    rw [P.horiz, ← sub_smul, radius_smul, P.horiz, one_smul, zero_smul, sub_zero]
  simpa [tip] using h.titsEnd_ray hr

lemma port_ray {r : ℝ} (hr : 0 ≤ r) :
    (P.port w t t' y).ray 0 r = P.L w t t' (r • y) := by
  rw [port, Pack.cylEnd, LMS.actEnd_ray_zero, LMS.mulEnd_ray_zero, P.tip_ray w _ _ hr]
  rfl

lemma star_ray {r : ℝ} (hr : 0 ≤ r) :
    (P.star w t t' y).ray 0 r = P.R' w t t' (r • y) := by
  rw [star, Pack.lcylEnd, LMS.actEnd_ray_zero, ← port, P.port_ray w _ _ _ hr]
  rfl

lemma tip_zero : P.tip w t 0 = 0 := by
  refine dist_eq_zero.mp (end_dist fun r hr => ?_)
  rw [P.tip_ray w _ _ hr.le]
  simp

lemma tip_dist : dist (P.tip w t y) (P.tip w t z) = radius t (y - z) := by
  refine end_dist fun r hr => ?_
  rw [P.tip_ray w _ _ hr.le, P.tip_ray w _ _ hr.le, P.horiz, ← smul_sub, radius_smul,
    abs_of_pos hr]

lemma tip_orth : dist (P.port w t t' y) (P.star w t t' z) = √(varSq t y + varSq t' z) := by
  refine end_dist fun r hr => ?_
  rw [P.port_ray w _ _ _ hr.le, P.star_ray w _ _ _ hr.le, P.orth, varSq_smul, varSq_smul,
    ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]

lemma tip_join :
    dist (w.M.actEnd (p.spin (P.join t t')) (P.port w t t' y))
      (P.tip w (t+t') ((1/2 : ℝ) • y)) = radius (t+t') y / 2 ∧
    dist (w.M.actEnd (p.spin (P.join t t')) (P.star w t t' y))
      (P.tip w (t+t') ((1/2 : ℝ) • y)) = radius (t+t') y / 2 := by
  constructor
  all_goals
    refine end_dist fun r hr => ?_
    rw [LMS.actEnd_ray_zero, P.tip_ray w _ _ hr.le, smul_comm r]
    have h := P.join_estimate w t t' (r • y) (P.orth_self w ..)
  · rw [P.port_ray w _ _ _ hr.le, h.1, radius_smul, abs_of_pos hr, mul_div_assoc]
  · rw [P.star_ray w _ _ _ hr.le, h.2.1, radius_smul, abs_of_pos hr, mul_div_assoc]

lemma tip_call (k : ℝ) :
    gap (P.star w t t y) (shift (P.port w t t y) k) =
      callPayoff (gaussianReal 0 (2 * varSq t y).toNNReal) k := by
  refine tendsto_nhds_unique ((Tits.tracks_ray _ 0).tendsto_gap (Tits.tracks_ray _ 0))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  have h : (gaussianReal 0 (2 * varSq t y).toNNReal).map (r * ·) =
      gaussianReal 0 (2 * varSq t (r • y)).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, varSq_smul, mul_left_comm, Real.toNNReal_mul
      (sq_nonneg _)]
    congr 2
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  rw [P.star_ray w _ _ _ hr.le, Tits.shift_ray _ _ _ hr.le, P.port_ray w _ _ _ hr.le,
    P.call, ← h, callPayoff_map_mul _ hr.le, mul_div_cancel_left₀ _ hr.ne']

lemma tip_gate (M : (c.binary t).Mat (c.binary t)) (hm : LAND.Live M) :
    ∃ g : Switch s (Ω t) (Ω t), ((q).map g.f).IsIso ∧ (q).map g.f = (F).map _ _ M ∧
      w.M.actEnd (p.spin g) (P.tip w t y) = P.tip w t y := by
  obtain ⟨g, iso, eq, h⟩ := P.gate t M hm
  refine ⟨g, iso, eq, dist_eq_zero.mp (end_dist fun r hr => ?_)⟩
  rw [LMS.actEnd_ray_zero, P.tip_ray w _ _ hr.le, mul_zero, dist_eq_zero]
  obtain ⟨m, a, b⟩ := h (r • y)
  exact ((Pack.rep_move a (P.rep w _ _)).of_dist b).unique (P.rep w _ _)

end Pulse
end OAI.ArithmeticGeometry.Langlands.LAND.Local
