module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.AxisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.EvolutionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Reading the draw after realization

In Rg3 the evolution estimates are available in slab coordinates.
Here we transfer the moment tests into world units, in which we give
the draw back to the geometric argument.

The small-scale parameters themselves will be **kept**. The readback
maps the observation footprints into the slab footprints. A segment
direction of size 1 to 2 becomes shorter than 1; by subtracting
two longer segments we can still use the tests. This costs a fixed
factor, absorbed by the contraction on tensor components. This is
a convenience to use the same kernel theorem as on the cylinder.

We also recover the actual conformal fields on a fixed open collar
above the bottom. The frame readout uses just the **low** part of
the realized fields (the connection with the insertion subtracted).
This keeps it close to the effective one, so that in the past we
can include the new vertex.

See `Screen`, `Projects`, `Readout`, `recover`. The argument is
independent of welding at the bottom. Using separate rulers in the
past and future will allow us to keep the periodic closing region
within suitable time bounds all the way to the edge.

Finally we fit the two sides using the weld and read the physical
data, bringing in `Film` (effective identification of the constructed
slabs with the given geometry). See `cache_of_films` at the end.

There are two variants, according to the quiet shapes on the two
sides. In the twin variant (PRS) we invoke vertex recovery on both
sides; see `twinCache_of_films`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false

sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open Bichar Geometry.Kernel
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

@[expose] public section

/-- Slab time 1 corresponds to T world units;
slab coordinate 1 to W world units spatially. -/
structure Ruler where
  T : ℝ
  W : ℝ
  large : 4 ≤ T
  le : T ≤ W
  room : 4 * W ≤ T ^ 2

namespace Ruler

variable (U : Ruler)

/-- World to slab. -/
def scale := resize U.T⁻¹ U.W⁻¹

/-- Slab to world. -/
def world := resize U.T U.W

lemma t_pos : 0 < U.T := (by norm_num : (0 : ℝ) < 4).trans_le U.large

lemma w_pos : 0 < U.W := U.t_pos.trans_le U.le

lemma it_pos : 0 < U.T⁻¹ := inv_pos.mpr U.t_pos

lemma it_le : U.T⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) U.large

@[simp] lemma scale_world (x : V 4) : U.scale (U.world x) = x :=
  Resize.inv U.t_pos.ne' U.w_pos.ne' x

@[simp] lemma world_scale (x : V 4) : U.world (U.scale x) = x :=
  Resize.inv' U.t_pos.ne' U.w_pos.ne' x

@[simp] lemma scale_time (x : V 4) : U.scale x 0 = U.T⁻¹ * x 0 := Resize.time ..

@[simp] lemma scale_space (x : V 4) : sp (U.scale x) = U.W⁻¹ • sp x := Resize.space ..

@[simp] lemma world_time (x : V 4) : U.world x 0 = U.T * x 0 := Resize.time ..

@[simp] lemma world_space (x : V 4) : sp (U.world x) = U.W • sp x := Resize.space ..

@[simp] lemma scale_tx (t : ℝ) (x : V 3) :
    U.scale (tx t x) = tx (U.T⁻¹ * t) (U.W⁻¹ • x) := Resize.tx_eq ..

@[simp] lemma world_tx (t : ℝ) (x : V 3) :
    U.world (tx t x) = tx (U.T * t) (U.W • x) := Resize.tx_eq ..

lemma resize_le {a b c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) (x : V 4) :
    ‖resize a b x‖ ≤ c * ‖x‖ := by
  rw [Resize.apply, norm_tx, norm_mul, norm_smul]
  have hc := (norm_nonneg a).trans ha
  exact max_le (mul_le_mul ha (norm_le_pi_norm x 0) (norm_nonneg _) hc)
    (mul_le_mul hb (norm_sp_le x) (norm_nonneg _) hc)

lemma world_le (x : V 4) : ‖U.world x‖ ≤ U.W * ‖x‖ :=
  resize_le (by simpa [Real.norm_of_nonneg U.t_pos.le] using U.le)
    (Real.norm_of_nonneg U.w_pos.le).le x

lemma scale_le (x : V 4) : ‖U.scale x‖ ≤ 4⁻¹ * ‖x‖ := by
  refine resize_le ?_ ?_ x
  · exact (Real.norm_of_nonneg U.it_pos.le).le.trans U.it_le
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr U.w_pos.le)]
    exact inv_anti₀ (by norm_num) (U.large.trans U.le)

lemma shrinks (x : V 4) : ‖U.scale x‖ ≤ ‖x‖ :=
  (U.scale_le x).trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))

lemma norm_scale : ‖U.scale‖ ≤ 1 :=
  U.scale.opNorm_le_bound zero_le_one fun x => (U.shrinks x).trans_eq (one_mul _).symm

lemma dist_scale (x y : V 4) : dist (U.scale x) (U.scale y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact U.shrinks _

def factor (i : Fin 4) := if i = 0 then U.T⁻¹ else U.W⁻¹

lemma factor_mem (i) : U.factor i ∈ Ioc 0 U.T⁻¹ := by
  unfold factor
  split
  · exact ⟨U.it_pos, le_rfl⟩
  · exact ⟨inv_pos.mpr U.w_pos, inv_anti₀ U.t_pos U.le⟩

lemma scale_apply (x : V 4) (i : Fin 4) : U.scale x i = U.factor i * x i := by
  refine Fin.cases (by simp [factor]) (fun j => ?_) i
  rw [← sp_apply (U.scale x), scale_space, Pi.smul_apply, sp_apply, smul_eq_mul,
    factor, ite_eq_right j.succ_ne_zero]

lemma jac (x) : jacmat U.scale x = Matrix.diagonal U.factor := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacmat_mulVec, ContinuousLinearMap.fderiv]
  exact funext fun j => by rw [scale_apply, Matrix.mulVec_diagonal]

lemma jac_det (x) : (jacmat U.scale x).det ≠ 0 :=
  Resize.det U.it_pos.ne' (inv_pos.mpr U.w_pos).ne' _

lemma world_det (x) : (jacmat U.world x).det ≠ 0 :=
  Resize.det U.t_pos.ne' U.w_pos.ne' _

def coeff (i j) := U.factor i * U.factor j

lemma coeff_pos (i j) : 0 < U.coeff i j :=
  mul_pos (U.factor_mem i).1 (U.factor_mem j).1

lemma coeff_le (i j) : U.coeff i j ≤ (U.T ^ 2)⁻¹ := by
  rw [← inv_pow, pow_two]
  exact mul_le_mul (U.factor_mem i).2 (U.factor_mem j).2 (U.factor_mem j).1.le U.it_pos.le

lemma coeff_le_one (i j) : U.coeff i j ≤ 1 :=
  (U.coeff_le i j).trans (inv_le_one_of_one_le₀
    (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 4).trans U.large)))

/-- Tensor component scaling from slab to world. -/
def tensor : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
  { toFun A := Matrix.of fun i j => U.coeff i j * A i j
    map_add' _ _ := Matrix.ext fun _ _ => mul_add ..
    map_smul' c _ := Matrix.ext fun _ _ => mul_left_comm _ c _ }

lemma tensor_apply (A i j) : U.tensor A i j = U.coeff i j * A i j := rfl

lemma tensor_le (A) : ‖U.tensor A‖ ≤ ‖A‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_
  rw [tensor_apply, norm_mul, Real.norm_of_nonneg (U.coeff_pos i j).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (U.coeff_le_one i j)).trans
    (Matrix.norm_entry_le_entrywise_sup_norm A)

lemma norm_tensor : ‖U.tensor‖ ≤ 1 :=
  U.tensor.opNorm_le_bound zero_le_one fun A => (U.tensor_le A).trans_eq (one_mul _).symm

lemma pullback (g : Met) : Coord.pullback U.scale g = U.tensor ∘ g ∘ U.scale := by
  funext z
  ext i j
  rw [Coord.pullback, pull, jac, Matrix.mul_diagonal, Matrix.diagonal_transpose,
    Matrix.diagonal_mul, mul_right_comm]
  rfl

end Ruler
end
namespace Ruler

variable (U : Ruler) {s : Scale} {m : ℕ}

/-! ## Shorter segments -/

def span (s : Scale) := s.shiftRadius + 2 * s.η

lemma span_le (hs : s.Good m) : span s ≤ s.reach := by
  rw [span, Scale.reach, add_assoc]
  exact le_add_of_nonneg_left hs.pairRadius_pos.le

variable {z x v : V 4}

lemma dist_step (hs : s.Good m) (hx : dist x z ≤ s.shiftRadius) {t : ℝ}
    (ht : 0 ≤ t) (hv : t * ‖v‖ ≤ 2) :
    dist (x + (t * s.η) • v) z ≤ span s := by
  refine (dist_triangle _ x z).trans ?_
  rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (mul_nonneg ht hs.η_pos.le),
    mul_right_comm, span, add_comm s.shiftRadius]
  exact add_le_add (mul_le_mul_of_nonneg_right hv hs.η_pos.le) hx

lemma add_span (hx : dist x z ≤ span s) {w : V 4} (hw : ‖w‖ ≤ s.pairRadius) :
    dist (x + w) z ≤ s.reach := by
  refine (dist_triangle _ x z).trans ?_
  rw [dist_self_add_left, Scale.reach, add_assoc]
  exact add_le_add hw hx

lemma mean_split {f : V 4 → ℝ} (hs : s.Good m)
    (hc : ∀ x, dist x z ≤ span s → ContinuousAt f x)
    (hx : dist x z ≤ s.shiftRadius) (hv : ‖v‖ = 1)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    a * mean s f (a • v) x =
      (a + 1) * mean s f ((a + 1) • v) x - mean s f v (x + (a * s.η) • v) := by
  let F t := f (x + (t * s.η) • v)
  have c : ContinuousOn F (Icc 0 2) :=
    fun t ht => ((hc _ (dist_step hs hx ht.1 (by simpa [hv] using ht.2))).comp
      (f := fun t => x + (t * s.η) • v) (by fun_prop)).continuousWithinAt
  have stretch (b : ℝ) : b * mean s f (b • v) x = ∫ t in (0:ℝ)..b, F t := by
    have he : mean s f (b • v) x = ∫ t in (0:ℝ)..1, F (t*b) :=
      intervalIntegral.integral_congr fun t _ => by dsimp [F]; rw [smul_smul, mul_right_comm]
    rw [he, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]
  have tail : mean s f v (x + (a * s.η) • v) = ∫ t in a..a+1, F t := by
    have he : mean s f v (x + (a * s.η) • v) = ∫ t in (0:ℝ)..1, F (a+t) :=
      intervalIntegral.integral_congr fun t _ => by dsimp [F]; rw [add_mul, add_smul, add_assoc]
    rw [he, intervalIntegral.integral_comp_add_left, add_zero]
  rw [stretch, stretch, tail]
  refine eq_sub_of_add_eq (intervalIntegral.integral_add_adjacent_intervals
    (c.mono ?_).intervalIntegrable (c.mono ?_).intervalIntegrable)
  · rw [uIcc_of_le ha.1]
    exact Icc_subset_Icc_right (ha.2.trans (by norm_num))
  · rw [uIcc_of_le (le_add_of_nonneg_right zero_le_one)]
    exact Icc_subset_Icc ha.1 (by linarith only [ha.2])

/-- Stability extends to shorter segments at cost 4 / length.
To estimate the shifted shorter segment, use the stability tests
for a longer segment and its tail; both copies of the tail can
warm-start their test at z. -/
lemma shorter {f : V 4 → ℝ} (hs : s.Good m)
    (hc : ∀ x, dist x z ≤ span s → ContinuousAt f x)
    (st : Stable s z f) (hx : dist x z ≤ s.shiftRadius / 4)
    (hv : ‖v‖ ∈ Ioc 0 (1/2)) :
    ‖v‖ * |mean s f v x - mean s f v z| < 4 * s.e := by
  let a := ‖v‖
  let u := a⁻¹ • v
  have ha : a ∈ Icc 0 1 := ⟨hv.1.le, hv.2.trans (by norm_num)⟩
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.1)]
    exact inv_mul_cancel₀ hv.1.ne'
  have hv' : a • u = v := smul_inv_smul₀ hv.1.ne' v
  have hb : a + 1 ∈ Icc 1 2 := ⟨le_add_of_nonneg_left ha.1, by linarith only [ha.2]⟩
  have small := hs.shiftRadius_pos
  have hx' := hx.trans (show s.shiftRadius / 4 ≤ s.shiftRadius by linarith only [small])
  have step (w y : V 4) (hw : ‖w‖ ∈ Icc 1 2) (hy : dist y z ≤ s.shiftRadius) :
      |mean s f w y - mean s f w z| < s.e := by
    simpa using st w (y - z) hw.1 hw.2 (by simpa [dist_eq_norm] using hy)
  have tail (y : V 4) (hy : dist y z ≤ s.shiftRadius / 4) :
      |mean s f u (y + (a * s.η) • u) - mean s f u z| < s.e := by
    have hη : s.η ≤ s.shiftRadius :=
      hs.η_le.trans (Real.rpow_le_rpow_of_exponent_ge hs.r_pos hs.r_lt.le (by norm_num))
    refine step _ _ (by rw [hu]; norm_num) ((dist_triangle _ y z).trans ?_)
    rw [dist_self_add_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (mul_nonneg ha.1 hs.η_pos.le)]
    have h : a * s.η ≤ (1/2) * s.shiftRadius :=
      mul_le_mul hv.2 hη hs.η_pos.le (by norm_num)
    linarith only [h, hy, small]
  have long := step ((a+1) • u) x
    (by rwa [norm_smul, hu, mul_one, Real.norm_of_nonneg (zero_le_one.trans hb.1)]) hx'
  change a * _ < _
  rw [← abs_of_nonneg ha.1, ← abs_mul, mul_sub, ← hv',
    mean_split hs hc hx' hu ha, mean_split hs hc (by simpa using small.le) hu ha,
    sub_sub_sub_comm, ← mul_sub]
  rw [show 4 * s.e = 2 * s.e + (s.e + s.e) by ring]
  refine (abs_sub _ _).trans_lt (add_lt_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (zero_le_one.trans hb.1)]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hb.2 long (abs_nonneg _) (by norm_num)
  · refine (abs_sub_le _ (mean s f u z) _).trans_lt (add_lt_add (tail x hx) ?_)
    rw [abs_sub_comm]
    exact tail z (by rw [dist_self]; positivity)

lemma stable {G f : V 4 → ℝ} {c : ℝ} (hs : s.Good m)
    (hc : ∀ x, dist x (U.scale z) ≤ span s → ContinuousAt f x)
    (st : Stable s (U.scale z) f)
    (small : c ∈ Icc 0 ((U.T ^ 2)⁻¹))
    (pull : ∀ x, dist x z ≤ span s → G x = c * f (U.scale x)) :
    Stable s z G := by
  intro v w hv hv' hw
  have mean_eq (x) (hx : dist x z ≤ s.shiftRadius) :
      mean s G v x = c * mean s f (U.scale v) (U.scale x) := by
    rw [mean, mean, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [pull _ (dist_step hs hx ht.1 ((mul_le_of_le_one_left
      (norm_nonneg _) ht.2).trans hv')), map_add, map_smul]
  rw [mean_eq (z+w) (by simpa), mean_eq z (by simpa using hs.shiftRadius_pos.le),
    ← mul_sub, abs_mul, abs_of_nonneg small.1]
  have hx : dist (U.scale (z + w)) (U.scale z) ≤ s.shiftRadius / 4 := by
    rw [map_add, dist_self_add_left, div_eq_inv_mul]
    exact (U.scale_le w).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hv₀ : 1 ≤ U.W * ‖U.scale v‖ := hv.trans (by simpa using U.world_le (U.scale v))
  have hv₁ : U.W⁻¹ ≤ ‖U.scale v‖ := by rwa [← one_div, div_le_iff₀' U.w_pos]
  have hv₂ : ‖U.scale v‖ ∈ Ioc 0 (1/2) :=
    ⟨(inv_pos.mpr U.w_pos).trans_le hv₁,
     (U.scale_le v).trans (by linarith only [hv'])⟩
  have h4 : 0 < (4 : ℝ) := by norm_num
  have cost : 4 * c ≤ ‖U.scale v‖ := by
    have he := small.2.trans (inv_anti₀ (mul_pos h4 U.w_pos) U.room)
    rw [mul_inv] at he
    exact ((le_inv_mul_iff₀ h4).mp he).trans hv₁
  rw [← mul_lt_mul_iff_right₀ h4, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right cost (abs_nonneg _)).trans_lt
    (shorter hs hc st hx hv₂)

/-! ## Full tests -/

structure Scales (s : Scale) (G f : Met) (z : V 4) : Prop where
  cd : ∀ x, dist x (U.scale z) ≤ s.reach → ContDiffAt ℝ 50 f x
  eq : ∀ x, dist x z ≤ s.reach → G x = U.tensor (f (U.scale x))

namespace Scales

variable {U} {G f : Met} (h : U.Scales s G f z) (hs : s.Good m)
include h hs

omit hs in
lemma elem {x} (hx : dist x z ≤ s.reach) (i j) :
    G x i j = U.coeff i j * f (U.scale x) i j := by
  rw [h.eq _ hx]
  exact U.tensor_apply _ _ _

lemma jet :
    jnorm 50 (fun u => G (z + s.r • u)) 0 ≤
      jnorm 50 (fun u => f (U.scale z + s.r • u)) 0 := by
  let b u := f (U.scale z + s.r • u)
  have hb : ContDiffAt ℝ (↑(50 : ℕ)) b (U.scale 0) :=
    (h.cd _ (by simpa using hs.reach_pos.le)).comp _
      (f := fun u => U.scale z + s.r • u) (by fun_prop)
  have hc : Tendsto (fun u => z + s.r • u) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun u => z + s.r • u) by fun_prop).tendsto 0
  have he : (fun u => G (z + s.r • u)) =ᶠ[𝓝 0] U.tensor ∘ b ∘ U.scale := by
    filter_upwards [hc.eventually (Metric.closedBall_mem_nhds z hs.reach_pos)] with u hu
    dsimp [b]
    rw [h.eq _ hu, map_add, map_smul]
  rw [jnorm_congr he]
  refine (jnorm_clm_comp_of_le_one U.tensor
    (hb.comp _ U.scale.contDiff.contDiffAt) U.norm_tensor).trans ?_
  have hb' := jnorm_comp_clm U.scale hb
  rw [max_eq_left U.norm_scale, one_pow, one_mul, map_zero] at hb'
  exact hb'

lemma single (st : Single s (U.scale z) f) : Single s z G :=
  ⟨(h.jet hs).trans_lt st.jet, fun i j => U.stable hs
    (fun _ hx => (h.cd _ (hx.trans (span_le hs))).continuousAt.matrix_elem i j)
    (st.stable i j) ⟨(U.coeff_pos i j).le, U.coeff_le i j⟩
    (fun _ hx => h.elem (hx.trans (span_le hs)) i j)⟩

lemma pair (w : V 4) (hw : ‖w‖ ≤ s.pairRadius) (i j k l)
    (st : ∀ v : V 4, ‖v‖ ≤ s.pairRadius →
      Stable s (U.scale z) (fun x => f x i j * f (x+v) k l)) :
    Stable s z (fun x => G x i j * G (x+w) k l) := by
  have hu := (U.shrinks _).trans hw
  refine U.stable (c := U.coeff i j * U.coeff k l) hs ?_ (st _ hu) ?_ ?_
  · intro x hx
    refine ((h.cd x (hx.trans (span_le hs))).continuousAt.matrix_elem i j).mul ?_
    exact ((h.cd _ (add_span hx hu)).continuousAt.comp (f := fun x => x + U.scale w)
      (continuousAt_id.add continuousAt_const)).matrix_elem k l
  · exact ⟨mul_nonneg (U.coeff_pos i j).le (U.coeff_pos k l).le,
      (mul_le_of_le_one_right (U.coeff_pos i j).le (U.coeff_le_one k l)).trans (U.coeff_le i j)⟩
  · intro x hx
    rw [h.elem (hx.trans (span_le hs)), h.elem (add_span hx hw), map_add, mul_mul_mul_comm]

end Scales

lemma test [CurvatureAPI] {g h G H : Met} (hs : s.Good m)
    (hm : ∀ x, dist x (U.scale z) ≤ s.reach →
      Coord.IsMetricAt 52 g x ∧ Coord.IsMetricAt 52 h x)
    (he : ∀ x, dist x z ≤ s.reach →
      G =ᶠ[𝓝 x] Coord.pullback U.scale g ∧ H =ᶠ[𝓝 x] Coord.pullback U.scale h)
    (ht : Test s g h (U.scale z)) :
    Test s G H z := by
  have ho : U.Scales s (osc s G H) (osc s g h) z := by
    constructor
    · intro x hx
      obtain ⟨hg, hh⟩ := hm x hx
      exact (contDiffAt_const (c := s.r⁻¹)).smul
        ((hh.1.sub hg.1).of_le (by decide : (50 : ℕ∞ω) ≤ 52))
    · intro x hx
      rw [osc, osc, (he x hx).1.eq_of_nhds, (he x hx).2.eq_of_nhds, U.pullback, U.pullback,
        map_smul, map_sub]
      rfl
  have hr : U.Scales s (ricDiff G H) (ricDiff g h) z := by
    constructor
    · intro x hx
      obtain ⟨hg, hh⟩ := hm x hx
      exact (hh.ricci_contDiffAt (by decide)).sub (hg.ricci_contDiffAt (by decide))
    · intro x hx
      obtain ⟨hg, hh⟩ := hm _ ((U.dist_scale x z).trans hx)
      rw [ricDiff, ricDiff, Pi.sub_apply, Pi.sub_apply,
        Coord.ricci_congr (he x hx).1, Coord.ricci_congr (he x hx).2,
        (hg.of_le (by decide)).ricci_pullback U.scale.contDiff.contDiffAt (U.jac_det x),
        (hh.of_le (by decide)).ricci_pullback U.scale.contDiff.contDiffAt (U.jac_det x),
        U.pullback, U.pullback, map_sub]
      rfl
  exact ⟨ho.single hs ht.osc, hr.single hs ht.ric,
    fun w hw i j k l => ho.pair hs w hw i j k l (fun v hv => ht.pair v hv i j k l)⟩

/-! ## Observation from above the bottom

`S` here is any part of the slab on which we have both metrics and
their readback (in particular, it should be within the evolution
guard). We ask for the coarse slab estimate on S and the tests
wherever the enlarged footprint fits in S.
-/

structure Window (s : Scale) (S : Set (V 4)) (g h G H : Met) : Prop where
  reg {x : V 4} : x ∈ S → Coord.IsMetricAt 52 g x ∧ Coord.IsMetricAt 52 h x
  eq {y} : U.scale y ∈ S →
    G y = Coord.pullback U.scale g y ∧ H y = Coord.pullback U.scale h y
  coarse {x : V 4} : x ∈ S → ‖fderiv ℝ (h - g) x‖ ≤ s.K
  test {x : V 4} : Metric.closedBall x (20 * s.reach) ⊆ S → Test s g h x

namespace Window

variable {U} {S : Set (V 4)} {g h G H : Met}
  (w : U.Window s S g h G H) (hz : 0 ≤ z 0) {δ : ℝ}
  (room : ∀ x, dist x (U.scale z) < δ → 0 ≤ x 0 → x ∈ S)

lemma uniqueDiff : UniqueDiffOn ℝ {x : V 4 | 0 ≤ x 0} := by
  refine uniqueDiffOn_convex (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _) ⟨1, ?_⟩
  exact mem_interior_iff_mem_nhds.mpr ((continuous_apply _).tendsto _
    (le_mem_nhds (by simp)))

include w hz room

/-- Coarse pass. The room assumption is one-sided. Extend the
derivative identity to the bottom slice using differentiability
of the metrics themselves (we will have this even though the
readback identification is only made through the slice). -/
theorem observe_coarse (hd : 0 < δ)
    (diff : DifferentiableAt ℝ (H - G) z) :
    ‖fderiv ℝ (H - G) z‖ ≤ s.K := by
  have hs := room (U.scale z) (by simpa) (by rw [scale_time]; exact mul_nonneg U.it_pos.le hz)
  have he : H - G =ᶠ[𝓝[{y | 0 ≤ y 0}] z] U.tensor ∘ (h - g) ∘ U.scale := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [U.scale.continuous.continuousAt.eventually
      (Metric.ball_mem_nhds (U.scale z) hd)] with y hy ht
    obtain ⟨hg, hh⟩ := w.eq (room _ hy (by rw [scale_time]; exact mul_nonneg U.it_pos.le ht))
    dsimp
    rw [hh, hg, U.pullback, U.pullback, map_sub]
    rfl
  have hfg : DifferentiableAt ℝ (h - g) (U.scale z) :=
    ((w.reg hs).2.1.sub (w.reg hs).1.1).differentiableAt (by decide)
  have df := U.tensor.hasFDerivAt.comp z (hfg.hasFDerivAt.comp z U.scale.hasFDerivAt)
  rw [← diff.fderivWithin (uniqueDiff _ hz), he.fderivWithin_eq_of_mem hz,
    df.differentiableAt.fderivWithin (uniqueDiff _ hz), df.fderiv]
  refine (U.tensor.opNorm_comp_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) U.norm_tensor).trans ?_)
  exact ((fderiv ℝ (h - g) (U.scale z)).opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) U.norm_scale).trans (w.coarse hs))

omit hz

/-- Test pass for high-enough points and small-enough footprint. -/
theorem observe_test [CurvatureAPI] (hs : s.Good m)
    (small : s.reach * s.K ^ 2 < min δ (U.T⁻¹) / 20)
    (ht : s.K⁻¹ ^ 2 ≤ z 0) :
    Test s G H z := by
  have rp := hs.reach_pos
  have hk := pow_pos hs.K_pos 2
  rw [lt_div_iff₀' (by norm_num), ← mul_assoc, lt_min_iff] at small
  have hδ : 20 * s.reach < δ :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs.K_gt.le)).trans_lt small.1
  have hr : 20 * s.reach < U.scale z 0 := by
    rw [scale_time]
    rw [inv_pow] at ht
    exact ((lt_mul_inv_iff₀ hk).mpr small.2).trans_le
      (mul_le_mul_of_nonneg_left ht U.it_pos.le)
  have sub : Metric.closedBall (U.scale z) (20 * s.reach) ⊆ S := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    have hy := (dist_le_pi_dist x (U.scale z) 0).trans hx
    rw [Real.dist_eq, abs_le] at hy
    exact room x (hx.trans_lt hδ) (by linarith only [hr, hy.1])
  have hreach : s.reach < 20 * s.reach := by linarith only [rp]
  refine U.test hs (fun x hx => w.reg (sub (hx.trans hreach.le))) ?_ (w.test sub)
  intro y hy
  have hh : dist (U.scale y) (U.scale z) < 20 * s.reach :=
    (U.dist_scale y z).trans_lt (hy.trans_lt hreach)
  have he := U.scale.continuous.continuousAt.eventually (Metric.closedBall_mem_nhds_of_mem hh)
  exact ⟨he.mono (fun _ hx => (w.eq (sub hx)).1), he.mono (fun _ hx => (w.eq (sub hx)).2)⟩

end Window
end Ruler

/-! ## Reading a slab -/

open Cartan Quiet CEFE

namespace Ruler

variable (L : Ruler)

/-- World metric from a slab. -/
@[expose] public def view (s : Slab) : Met := Coord.pullback L.scale s.g

/-- Read a raw development as a cap in world units. -/
def lift (X : V 4 → Raw) : Cap := (cap X).pull L.scale 1

lemma lift_g (X : V 4 → Raw) : (L.lift X).g = Coord.pullback L.scale (cap X).g :=
  funext fun _ => by simp [lift, Cap.pull]

lemma lift_Ω (X : V 4 → Raw) (z) : (L.lift X).Ω z = (cap X).Ω (L.scale z) := one_mul _

/-- Scaling of components of a frame. -/
def frame (a : FrameData) : FrameData :=
  (a.1, fun i => L.factor i • a.2 i)

/-- Background frame in world units. -/
def backdrop (s : Slab) (z : V 4) :=
  L.frame ((s.u (L.scale z)).I, (s.u (L.scale z)).A)

end Ruler

/-- Observation screen in world coordinates. We will use one per
side; the collar contains the entire quiet side, the enlargement
gives room for the observation segments (even in slab units), and
is where we extend through the bottom. -/
structure Screen where
  /-- Open collar. -/
  U : Set (V 4)
  /-- Compact enlargement. -/
  C : Set (V 4)
  /-- Available aperture in slab units. -/
  ρ : ℝ

namespace Screen

/-- Watching a macro family on a screen. Its unshifted member
agrees with the supplied cap in metric and Ω. -/
structure Projects (S : Screen) (L : Ruler) (c : Cap) (v : ℝ → Slab) (n : ℕ) (δ : ℝ) : Prop where
  fam : Slab.Family v n δ
  enough : 60 ≤ n
  op : IsOpen S.U
  compact : IsCompact S.C
  aperture : 0 < S.ρ
  room {z x} : z ∈ S.U → dist x (L.scale z) < S.ρ → L.world x ∈ S.C
  margin {z} : z ∈ S.C → L.scale z ∈ Slab.margin δ
  guard {ℓ z} : |ℓ| ≤ δ → z ∈ S.C → ∀ᶠ y in 𝓝 z,
    0 ≤ y 0 → L.scale y ∈ (v ℓ).guard
  metric {z} : z ∈ S.C → c.g =ᶠ[𝓝 z] L.view (v 0)
  omega {z} : z ∈ S.C → c.Ω z = (v 0).Ω (L.scale z)

/-- What we read from a realized slab. The raw negative-time
extension `X` is kept for identification of bottom data. -/
structure Readout (S : Screen) (L : Ruler) (c : Cap) (bg : V 4 → FrameData) (ε : ℝ)
    (s : Slab) (u : V 4 → Split) (k : ℕ) (r : Scale) (small : ℝ)
    (X : V 4 → Raw) : Prop where
  agree {x : V 4} : 0 ≤ x 0 → X x = raw u x
  field {z} : z ∈ above S.U →
    ContDiffAt ℝ 1 X (L.scale z) ∧ TimeFrame (X (L.scale z)).cof ∧ Exact X 0 (L.scale z) 0
  vacuum {z} : z ∈ above S.U → ∀ᶠ y in 𝓝 z, (L.lift X).Vacuum k y
  framed : ∃ a : V 4 → FrameData, ∀ z ∈ above S.U,
    (∀ᶠ y in 𝓝 z, FrameAt (L.lift X) a y) ∧ dist (a z) (bg z) < ε
  omega {z} : z ∈ above S.U → jnorm 1 ((L.lift X).Ω - c.Ω) z < ε
  metric {z} : z ∈ above S.U → ‖(L.lift X).g z - c.g z‖ < ε
  ref {z} : z ∈ S.U →
    Sliced (L.view s z) ∧ ContDiffAt ℝ 60 (L.view s) z ∧ jnorm 60 (L.view s - c.g) z < ε
  coarse {z} : z ∈ above S.U → ‖fderiv ℝ ((L.lift X).g - L.view s) z‖ ≤ r.K
  test {z} : r.Good 0 → r.reach * r.K ^ 2 ≤ small →
    z ∈ above S.U → r.K⁻¹ ^ 2 ≤ z 0 → Test r (L.view s) (L.lift X).g z

end Screen

/-! ## Low observations

These are purely algebraic, including the first derivatives of Ω
read from parallelism.
-/

namespace Screen

def coframe (a : FrameData) := legsMat (legs a.2)

lemma continuous_coframe : Continuous coframe :=
  continuous_matrix fun i j =>
    ((continuous_apply i).comp (((continuous_apply j).comp continuous_snd).snd.fst))

def gram (a : FrameData) := pull (eta 4) (coframe a)

lemma continuous_gram : Continuous gram :=
  (continuous_coframe.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_coframe

def slope (i : Fin 4) (a : FrameData) : ℝ := -((a.2 i).act a.1).Ω

lemma continuous_slope (i) : Continuous (slope i) := by
  have h : Continuous (fun a : FrameData => (a.2 i).mat *ᵥ a.1.vec) :=
    (TAlg.matCL.continuous.comp ((continuous_apply i).comp continuous_snd)).matrix_mulVec
      (Tcr.vecCL.continuous.comp continuous_fst)
  simp only [TAlg.mulVec_vec] at h
  exact ((continuous_apply 0).comp h).neg

/-- A continuous expense dominating the Ω difference jet. -/
def expense (a b : FrameData) :=
  max ‖a.1.Ω - b.1.Ω‖ (∑ i, ‖slope i a - slope i b‖)

lemma continuous_expense : Continuous (Function.uncurry expense) :=
  (continuous_fst.fst.fst.sub continuous_snd.fst.fst).norm.max
    (continuous_finsetSum _ fun i _ =>
      (((continuous_slope i).comp continuous_fst).sub
        ((continuous_slope i).comp continuous_snd)).norm)

lemma expense_self (a) : expense a a = 0 := by simp [expense]

section

variable {z : V 4} {c d : Cap} {a b : V 4 → FrameData}

lemma pd_I (h : FrameAt c a z) (i) :
    pd i (fun y => (a y).1) z = -((a z).2 i).act (a z).1 :=
  eq_neg_of_add_eq_zero_left (congrFun h.parallel i)

lemma pd_Ω (h : FrameAt c a z) (i) :
    pd i (fun y => (a y).1.Ω) z = slope i (a z) := by
  exact (pd_fst (h.cd.fst.differentiableAt (by decide))).trans
    (congrArg Tcr.Ω (pd_I h i))

lemma jet (ha : ∀ᶠ y in 𝓝 z, FrameAt c a y) (hb : ∀ᶠ y in 𝓝 z, FrameAt d b y) :
    jnorm 1 (c.Ω - d.Ω) z ≤ expense (a z) (b z) := by
  have eq : c.Ω - d.Ω =ᶠ[𝓝 z] (fun y => (a y).1.Ω) - (fun y => (b y).1.Ω) :=
    (ha.and hb).mono fun _ h => congrArg₂ (· - ·) h.1.Ω h.2.Ω
  have h := ha.self_of_nhds
  have g := hb.self_of_nhds
  rw [jnorm_congr eq, jnorm_succ', jnorm_zero]
  refine max_le_max le_rfl ((norm_fderiv_le_sum_pd _ _).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by
    rw [pd_sub, pd_Ω h, pd_Ω g]
    · exact h.cd.fst.fst.differentiableAt (by decide)
    · exact g.cd.fst.fst.differentiableAt (by decide)

end
end Screen

/-! ## Moving a frame from slab to world -/

namespace Ruler

variable (L : Ruler) {c d : Cap} {a : V 4 → FrameData} {z : V 4}

lemma scale_single (i : Fin 4) :
    L.scale (Pi.single i 1) = L.factor i • Pi.single i 1 := by
  funext j
  rw [scale_apply, Pi.smul_apply, smul_eq_mul]
  obtain rfl | h := eq_or_ne j i
  · rfl
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

lemma sliced {g : Met} (h : Sliced (g (L.scale z))) :
    Sliced (Coord.pullback L.scale g z) :=
  Resize.sliced L.it_pos.ne' (inv_ne_zero L.w_pos.ne') h

lemma cd_frame {k : ℕ∞ω} : ContDiff ℝ k L.frame :=
  contDiff_fst.prodMk (contDiff_pi.mpr fun i => (contDiff_pi.mp contDiff_snd i).const_smul _)

lemma cof_frame (p : FrameData) :
    Screen.coframe (L.frame p) = Screen.coframe p * jacmat L.scale z := by
  rw [L.jac]
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  rfl

lemma smul_act (b : TAlg) (I : Tcr) (s : ℝ) :
    (s • b).act I = s • b.act I := by
  apply Tcr.vec_injective
  rw [← TAlg.mulVec_vec, TAlg.mat_smul, Matrix.smul_mulVec, Tcr.vec_smul, TAlg.mulVec_vec]

lemma frame_at (h : FrameAt c a (L.scale z))
    (hg : d.g z = Coord.pullback L.scale c.g z)
    (ho : d.Ω z = c.Ω (L.scale z)) :
    FrameAt d (L.frame ∘ a ∘ L.scale) z where
  cd := L.cd_frame.contDiffAt.comp _ (h.cd.comp _ L.scale.contDiff.contDiffAt)
  metric := by
    change _ = pull _ (Screen.coframe (L.frame (a (L.scale z))))
    rw [hg, L.cof_frame (z := z), pull_mul, Coord.pullback, h.metric]
    rfl
  sliced := hg.symm ▸ L.sliced h.sliced
  Ω := ho.trans h.Ω
  norm := h.norm
  parallel := by
    funext i
    change pd i ((fun y => (a y).1) ∘ L.scale) z +
      (L.factor i • (a (L.scale z)).2 i).act (a (L.scale z)).1 = 0
    rw [pd_comp (h.cd.fst.differentiableAt (by decide)) L.scale.differentiableAt, pd,
      ContinuousLinearMap.fderiv, L.scale_single, map_smul, smul_act, ← smul_add]
    exact (congrArg (L.factor i • ·) (congrFun h.parallel i)).trans (smul_zero _)

end Ruler

/-! ## Slab companion -/

namespace Screen

variable {x : V 4} {X : V 4 → Raw} {Y : Current} {u : V 4 → Split}

/-- Bare frame. -/
def bare (p : Raw) : FrameData := (p.I, p.A)

/-- Low part of a split field. -/
def low (b : Split) : FrameData := (b.I, b.U)

lemma frame_bare (h : Exact X 0 x Y) (cd : ContDiffAt ℝ 2 X x)
    (hs : Sliced ((cap X).g x)) :
    FrameAt (cap X) (bare ∘ X) x :=
  ⟨cd.fst.prodMk cd.snd.fst, rfl, hs, rfl, h.normEq, congrArg Res.E h.eqn⟩

/-- Frame after subtracting the insertion specified by the split field. -/
def companion (X : V 4 → Raw) (u : V 4 → Split) (x : V 4) : FrameData :=
  ((X x).I, (X x).A - insertJ₁ (X x).I (u x).a)

lemma companion_raw (e : X x = raw u x) :
    companion X u x = low (u x) := by
  rw [companion, e]
  exact Prod.ext rfl (add_sub_cancel_right _ _)

lemma sub_act (b : TAlg) (I : Tcr) (a : LorAlg) :
    (b - insertJ I a).act I = b.act I := by
  apply Tcr.vec_injective
  rw [← TAlg.mulVec_vec, TAlg.mat_sub, Matrix.sub_mulVec, insertJ_mulVec_i, sub_zero, TAlg.mulVec_vec]

lemma cd_insert {I : V 4 → Tcr} {a : V 4 → LorAlg} {k : ℕ∞ω}
    (hi : ContDiffAt ℝ k I x) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun y => insertJ (I y) (a y)) x := by
  have m := LorAlg.matCL.contDiff.contDiffAt.comp x ha
  have h : ContDiffAt ℝ k (fun y => (a y).act (I y).n) x := by
    simp only [← LorAlg.mat_mulVec]
    exact m.matrix_mulVec hi.snd.fst
  exact contDiffAt_const.prodMk (contDiffAt_const.prodMk (h.neg.prodMk (hi.fst.smul ha)))

lemma frame_companion (h : Exact X 0 x Y) (cd : ContDiffAt ℝ 2 X x)
    (tf : TimeFrame (X x).cof) (cu : ContDiffAt ℝ 2 u x) :
    FrameAt (cap X) (companion X u) x where
  cd := cd.fst.prodMk (cd.snd.fst.sub
    (contDiffAt_pi.mpr fun i => cd_insert cd.fst (contDiffAt_pi.mp cu.snd.snd.snd i)))
  metric := by
    have : legs (companion X u x).2 = legs (X x).A := funext fun _ => sub_zero _
    rw [this]; rfl
  sliced := tf.sliced
  Ω := rfl
  norm := h.normEq
  parallel := by
    funext i
    change _ + ((X x).A i - insertJ (X x).I ((u x).a i)).act (X x).I = 0
    rw [sub_act]
    exact congrFun (congrArg Res.E h.eqn) i

end Screen

/-! ## The accuracy required -/

namespace Screen

/-- A slab low reading `p` which, transferred, is close enough to
a world reading `b`. -/
structure Fine (L : Ruler) (ε : ℝ) (b p : FrameData) : Prop where
  time : TimeFrame (coframe p)
  ne : p.1 ≠ 0
  frame : dist (L.frame p) b < ε
  metric : dist (gram (L.frame p)) (gram b) < ε
  omega : expense (L.frame p) b < ε

lemma fine_limit {L : Ruler} {ε : ℝ} (hε : 0 < ε) {p : FrameData}
    (ht : TimeFrame (coframe p)) (hp : p.1 ≠ 0)
    {ι : Type} {l : Filter ι} {a b : ι → FrameData}
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 (L.frame p))) :
    ∀ᶠ i in l, Fine L ε (b i) (a i) := by
  have hc := (L.cd_frame (k := 0)).continuous.tendsto p |>.comp ha
  have cg := continuous_gram.tendsto (L.frame p)
  have he := ((continuous_expense.tendsto _).comp (hc.prodMk_nhds hb))
  filter_upwards [
    ((continuous_coframe.tendsto p).comp ha).eventually ht.eventually,
    ((continuous_fst.tendsto p).comp ha).eventually_ne hp,
    (hc.dist hb).eventually_lt_const (show _ < ε by simpa),
    ((cg.comp hc).dist (cg.comp hb)).eventually_lt_const (show _ < ε by simpa),
    he.eventually_lt_const (show _ < ε by simpa [Function.uncurry, expense_self])
  ] with i t n f m o using ⟨t, n, f, m, o⟩

variable {S : Screen} {L : Ruler} {c : Cap} {v : ℝ → Slab} {n : ℕ} {δ ε ℓ : ℝ}
variable {z : V 4} (h : S.Projects L c v n δ)

namespace Projects

include h

lemma order : (60 : ℕ∞ω) ≤ n := by exact_mod_cast h.enough

lemma zero : |(0 : ℝ)| ≤ δ := by simpa using h.fam.pos.le

lemma sub : S.U ⊆ S.C := fun z hz => by
  simpa using h.room hz (x := L.scale z) (by simpa using h.aperture)

lemma safe (hl : |ℓ| ≤ δ) (hz : z ∈ above S.C) : L.scale z ∈ (v ℓ).guard :=
  (h.guard hl hz.1).self_of_nhds hz.2

lemma solves (hl : |ℓ| ≤ δ) (hz : z ∈ S.C) :
    (v ℓ).Solves n (L.scale z) :=
  (h.fam.good hl).solves (h.margin hz)

lemma frame (hz : z ∈ S.U) :
    FrameAt c (L.backdrop (v 0)) z := by
  have hw := h.sub hz
  have s := h.solves h.zero hw
  exact L.frame_at (frame_bare s.field (s.cd.of_le ((by decide : (2 : ℕ∞ω) ≤ 60).trans h.order))
      s.sliced)
    (h.metric hw).eq_of_nhds (h.omega hw)

lemma joint (hl : |ℓ| ≤ δ) (hz : z ∈ S.C) :
    ContDiffAt ℝ 60 (fun a : ℝ × V 4 => (v a.1).u (L.scale a.2)) (ℓ, z) :=
  ((h.fam.cd hl (h.margin hz)).of_le h.order).comp (ℓ, z)
    (contDiffAt_fst.prodMk (L.scale.contDiff.contDiffAt.comp _ contDiffAt_snd))

lemma cd_view (hl : |ℓ| ≤ δ) (hz : z ∈ S.C) :
    ContDiffAt ℝ 60 (fun a : ℝ × V 4 => L.view (v a.1) a.2) (ℓ, z) := by
  simp only [Ruler.view, L.pullback]
  exact L.tensor.contDiff.contDiffAt.comp _ (cd_rawmetric (h.joint hl hz))

lemma view (hl : |ℓ| ≤ δ) (hz : z ∈ S.C) :
    Sliced (L.view (v ℓ) z) ∧ ContDiffAt ℝ 60 (L.view (v ℓ)) z :=
  ⟨L.sliced (h.solves hl hz).sliced,
    (h.cd_view hl hz).comp z ((contDiffAt_const (c := ℓ)).prodMk contDiffAt_id)⟩

lemma tendsView (hz : z ∈ S.C) :
    TendsCAt 60 (𝓝 0) (fun ℓ => L.view (v ℓ)) c.g z := by
  have t := ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
    (h.cd_view h.zero hz).tendsCAt
  exact t.congr (.of_forall fun _ => rfl) (h.metric hz).symm

/-- O(θ) precision suffices, uniformly, on the slab low data and
the seam shift, to make all ordinary low errors small. -/
lemma tolerance (hε : 0 < ε) :
    ∃ θ ∈ Ioc 0 δ, θ < min S.ρ L.T⁻¹ / 20 ∧
      ∀ ⦃ℓ z⦄, |ℓ| ≤ θ → z ∈ S.C →
        jnorm 60 (L.view (v ℓ) - c.g) z < ε ∧
        ∀ p, ‖p - bare ((v ℓ).u (L.scale z))‖ ≤ θ →
          Fine L ε (L.backdrop (v 0) z) p := by
  let A ℓ z := bare ((v ℓ).u (L.scale z))
  have good : ∀ᶠ e : ℝ × FrameData in 𝓝 (0, 0), ∀ z ∈ S.C,
      jnorm 60 (L.view (v e.1) - c.g) z < ε ∧
      Fine L ε (L.backdrop (v 0) z) (A e.1 z + e.2) := by
    refine h.compact.eventually_forall_of_forall_eventually fun z hz => ?_
    let l := 𝓝 (((0 : ℝ), (0 : FrameData)), z)
    have hy : Tendsto Prod.snd l (𝓝 z) := continuous_snd.tendsto _
    have he : Tendsto (fun p => (p.1.1, p.2)) l (𝓝 (0, z)) :=
      (continuous_fst.fst.prodMk continuous_snd).tendsto _
    refine Eventually.and ?_ ?_
    · rw [nhds_prod_eq] at he
      exact ((h.tendsView hz).tendsto_jnorm_sub (k := 60) le_rfl |>.comp he).eventually_lt_const hε
    · have s := h.solves h.zero hz
      have ht : TimeFrame (coframe (A 0 z)) := by
        change TimeFrame ((v 0).e _)
        rw [s.cof]
        exact timeFrame_sliceCoframe s.sliced
      have t : Tendsto (Function.uncurry A) (𝓝 (0, z)) (𝓝 (A 0 z)) :=
        ((h.joint h.zero hz).fst.prodMk (h.joint h.zero hz).snd.fst).continuousAt
      refine fine_limit hε ht s.ne ?_ ?_
      · simpa using (t.comp he).add (continuous_fst.snd.tendsto ((0, 0), z))
      · exact ((L.cd_frame (k := 0)).continuous.tendsto _).comp
          (t.comp (tendsto_const_nhds.prodMk_nhds hy))
  obtain ⟨b, bp, hb⟩ := Metric.eventually_nhds_iff.mp good
  obtain ⟨θ, hp, hs⟩ := exists_between
    (lt_min (lt_min bp h.fam.pos) (div_pos (lt_min h.aperture L.it_pos) (by norm_num : (0:ℝ)<20)))
  rw [lt_min_iff, lt_min_iff] at hs
  refine ⟨θ, ⟨hp, hs.1.2.le⟩, hs.2, fun ℓ z hl hz => ⟨?_, fun p hq => ?_⟩⟩
  · exact (hb (y := (ℓ, 0)) (by simp [Prod.dist_eq, hl.trans_lt hs.1.1]) _ hz).1
  · have he : dist (ℓ, p - A ℓ z) (0, 0) < b := by
      simpa [Prod.dist_eq] using (max_le hl hq).trans_lt hs.1.1
    simpa using (hb he _ hz).2

end Projects

/-! ## Actual extension -/

variable {k : ℕ} {u : V 4 → Split} {X : V 4 → Raw}
variable {τ : ℝ} {r : Scale} {b : Slab.Bottom}

def patch (S : Screen) (L : Ruler) := L.scale '' above S.C

lemma patch_time (hz : z ∈ S.patch L) : 0 ≤ z 0 := by
  obtain ⟨y, hy, rfl⟩ := hz
  rw [L.scale_time]
  exact mul_nonneg L.it_pos.le hy.2

/-- Regular raw extension, even through the bottom. -/
structure Continues (S : Screen) (L : Ruler) (u : V 4 → Split) (k : ℕ) (X : V 4 → Raw) : Prop where
  agree {x : V 4} : 0 ≤ x 0 → X x = raw u x
  cd {x} : x ∈ S.patch L → ContDiffAt ℝ (↑(k+10 : ℕ)) X x
  tf {x} : x ∈ S.patch L → TimeFrame (X x).cof
  field {x} : x ∈ S.patch L → ∀ᶠ y in 𝓝 x, Exact X 0 y 0
  ne {x} : x ∈ S.patch L → (X x).I ≠ 0

lemma cof_raw (u : V 4 → Split) (x) :
    (raw u x).cof = (u x).cof := Split.raw_cof _ _

lemma metric_raw (u : V 4 → Split) : Slab.metric u = (cap (raw u)).g := by
  ext x : 1
  unfold Slab.metric
  rw [← cof_raw]; rfl

namespace Projects

include h

lemma patch_of (hz : z ∈ above S.U) : L.scale z ∈ S.patch L :=
  ⟨z, ⟨h.sub hz.1, hz.2⟩, rfl⟩

variable (hl : |ℓ| ≤ δ)
include hl

lemma patch_near (hz : z ∈ S.patch L) :
    ∀ᶠ x in 𝓝 z, 0 ≤ x 0 → x ∈ (v ℓ).guard := by
  obtain ⟨y, hy, rfl⟩ := hz
  have ht : Tendsto L.world (𝓝 (L.scale y)) (𝓝 y) := by
    simpa using L.world.continuous.tendsto (L.scale y)
  filter_upwards [ht.eventually (h.guard hl hy.1)] with x hx h0
  simpa using hx (by rw [L.world_time]; exact mul_nonneg L.t_pos.le h0)

lemma patch_sub : S.patch L ⊆ (v ℓ).guard :=
  fun _ hz => (h.patch_near hl hz).self_of_nhds (patch_time hz)

lemma extend [Extend] [EvolutionAPI] [DivAPI] (back : (v ℓ).Back b (k+80) τ r u)
    (fine : ∀ z ∈ above S.C, Fine L ε (L.backdrop (v 0) z) (low (u (L.scale z)))) :
    ∃ X, Continues S L u k X := by
  have cp : IsCompact (S.patch L) :=
    (h.compact.inter_right (isClosed_le continuous_const (continuous_apply _))).image L.scale.continuous
  have reg (x) (hx : x ∈ S.patch L) :
      ContDiffAt ℝ (↑(k+10:ℕ) + 20) (raw u) x ∧ TimeFrame (raw u x).cof := by
    rw [cof_raw]
    refine ⟨EvolutionAPI.cd_raw ((back.cd (h.patch_sub hl hx)).of_le ?_), ?_⟩
    · norm_cast; omega
    · obtain ⟨z, hz, rfl⟩ := hx
      exact (fine z hz).time
  have field (x) (hx : x ∈ S.patch L) : ∀ᶠ y in 𝓝 x, 0 ≤ y 0 → Exact (raw u) 0 y 0 := by
    obtain ⟨cd, tf⟩ := reg x hx
    filter_upwards [h.patch_near hl hx, (cd_rawcof cd).continuousAt.eventually tf.eventually]
      with y hy ht h0
    have cu : ContDiffAt ℝ 2 u y := (back.cd (hy h0)).of_le (by norm_cast; omega)
    exact ⟨ht.det, back.norm (hy h0),
      (unsplit_zero (cu.of_le (by decide)) cu.snd.snd.snd _).mpr (back.eqn (hy h0))⟩
  obtain ⟨X, pos, hX⟩ :=
    Extend.negative (k := k+10) (by omega) cp (fun _ => patch_time) _ reg field
  refine ⟨X, fun hx => pos _ hx, fun hx => (hX _ hx).self_of_nhds.1,
    fun hx => (hX _ hx).self_of_nhds.2.1, fun hx => (hX _ hx).mono (fun _ e => e.2.2), ?_⟩
  intro x hx
  rw [pos x (patch_time hx)]
  obtain ⟨z, hz, rfl⟩ := hx
  exact (fine z hz).ne

end Projects

namespace Continues

variable (e : Continues S L u k X)
include e

lemma vacuum [BridgeAPI] (hx : z ∈ S.patch L) :
    (cap X).Vacuum (↑(k+10 : ℕ)) z := by
  refine vacuum_of_exact (e.cd hx) (by norm_cast; omega) (e.field hx) (e.tf hx) ?_
  have c := (e.cd hx).of_le (show (1 : ℕ∞ω) ≤ _ by norm_cast; omega)
  filter_upwards [c.eventually (by decide), eventually_eventually_nhds.mpr (e.field hx),
    c.fst.continuousAt.eventually_ne (e.ne hx)] with y cy ey ney
  exact (CEFE.dense_iff cy ey.self_of_nhds.det
    (ey.mono fun _ h => congrArg Res.E h.eqn)).mpr ney

lemma world_vacuum [BridgeAPI] [CurvatureAPI] (hx : L.scale z ∈ S.patch L) :
    (L.lift X).Vacuum (↑(k+10 : ℕ)) z :=
  (e.vacuum hx).pull (by norm_cast; omega) L.scale.contDiff.contDiffAt (L.jac_det z)
    contDiffAt_const one_ne_zero (by
      change Sliced ((L.lift X).g z)
      rw [L.lift_g]
      exact L.sliced (e.tf hx).sliced)

omit e in
def witness (L : Ruler) (X : V 4 → Raw) (u : V 4 → Split) :=
  L.frame ∘ companion X u ∘ L.scale

lemma world_frame (hx : L.scale z ∈ S.patch L) (hu : ContDiffAt ℝ 2 u (L.scale z)) :
    ∀ᶠ y in 𝓝 z, FrameAt (L.lift X) (witness L X u) y := by
  have f : ∀ᶠ x in 𝓝 (L.scale z), FrameAt (cap X) (companion X u) x := by
    have cd := (e.cd hx).of_le (show (2 : ℕ∞ω) ≤ _ by norm_cast; omega)
    filter_upwards [e.field hx, cd.eventually (by decide),
      (cd_rawcof cd).continuousAt.eventually (e.tf hx).eventually, hu.eventually (by decide)]
      with x ex cx tx ux using frame_companion ex cx tx ux
  exact (L.scale.continuous.continuousAt.eventually f).mono
    (fun _ hf => L.frame_at hf (congrFun (L.lift_g X) _) (L.lift_Ω X _))

lemma witness_eq (hx : L.scale z ∈ S.patch L) :
    witness L X u z = L.frame (low (u (L.scale z))) :=
  congrArg L.frame (companion_raw (e.agree (patch_time hx)))

end Continues

lemma isMetric_raw (hx : ContDiffAt ℝ 52 X z) (hd : (X z).cof.det ≠ 0) :
    Coord.IsMetricAt 52 (cap X).g z :=
  ⟨cd_rawmetric hx, .of_forall fun _ => (isSymm_eta 4).pull _, Raw.det_metric hd⟩

namespace Projects

include h

lemma patch_room (hz : z ∈ S.U) (x) (hx : dist x (L.scale z) < S.ρ) (ht : 0 ≤ x 0) :
    x ∈ S.patch L :=
  ⟨L.world x, ⟨h.room hz hx, by simpa using mul_nonneg L.t_pos.le ht⟩, L.scale_world x⟩

lemma window [EvolutionAPI] (hl : |ℓ| ≤ δ) (back : (v ℓ).Back b (k+80) τ r u)
    (e : Continues S L u k X) :
    L.Window r (S.patch L) (v ℓ).g (Slab.metric u) (L.view (v ℓ)) (L.lift X).g where
  coarse hz := back.coarse (h.patch_sub hl hz)
  test hb := back.test (hb.trans (h.patch_sub hl))
  eq hz := by
    rw [L.lift_g, metric_raw]
    exact ⟨rfl, congrArg (fun a : Raw => pull a.metric _) (e.agree (patch_time hz))⟩
  reg {x} hx := by
    rw [metric_raw]
    have tf := e.tf hx
    rw [e.agree (patch_time hx)] at tf
    refine ⟨?_, isMetric_raw (EvolutionAPI.cd_raw
      ((back.cd (h.patch_sub hl hx)).of_le (by norm_cast; omega))) tf.det⟩
    obtain ⟨z, hz, rfl⟩ := hx
    have g := h.solves hl hz.1
    exact isMetric_raw (g.cd.of_le ((by decide : (52 : ℕ∞ω) ≤ 60).trans h.order))
      g.field.det

/-- Recovery on one screen. First set accuracy; then any sufficiently
fine readback works, to whatever order is available. -/
theorem recover [EvolutionAPI] [DivAPI] [BridgeAPI] [CurvatureAPI] [Extend]
    (hε : 0 < ε) :
    ∃ θ ∈ Ioc 0 δ, ∀ ⦃ℓ b k τ r u⦄, τ ≤ θ → |ℓ| ≤ θ →
      (v ℓ).Back b (k+80) τ r u →
      ∃ X, Readout S L c (L.backdrop (v 0)) ε (v ℓ) u k r τ X := by
  obtain ⟨θ, hp, hs, good⟩ := h.tolerance hε
  refine ⟨θ, hp, ?_⟩
  intro ℓ b k τ r u lt hl back
  have hδ := hl.trans hp.2
  have fine (z) (hz : z ∈ above S.C) :
      Fine L ε (L.backdrop (v 0) z) (low (u (L.scale z))) := by
    have hx := h.safe hδ hz
    exact (good hl hz.1).2 _ ((show _ ≤ τ from max_le (back.lowI hx) (back.lowU hx)).trans lt)
  obtain ⟨X, e⟩ := h.extend hδ back fine
  let a := Continues.witness L X u
  have f {z} (hz : z ∈ above S.U) := fine z ⟨h.sub hz.1, hz.2⟩
  have frame {z} (hz : z ∈ above S.U) : ∀ᶠ y in 𝓝 z, FrameAt (L.lift X) a y :=
    e.world_frame (h.patch_of hz)
      ((back.cd (h.patch_sub hδ (h.patch_of hz))).of_le (by norm_cast; omega))
  have w := h.window hδ back e
  refine ⟨X, e.agree, ?_, ?_, ⟨a, fun z hz => ⟨frame hz, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hx := h.patch_of hz
    exact ⟨(e.cd hx).of_le (by norm_cast; omega), e.tf hx, (e.field hx).self_of_nhds⟩
  · intro z hz
    exact ((e.world_vacuum (h.patch_of hz)).of_le (by norm_cast; omega)).eventually
      (by simp)
  · rw [show a z = _ from e.witness_eq (h.patch_of hz)]
    exact (f hz).frame
  · intro z hz
    refine (jet (frame hz) ((h.op.eventually_mem hz.1).mono (fun _ => h.frame))).trans_lt ?_
    rw [show a z = _ from e.witness_eq (h.patch_of hz)]
    exact (f hz).omega
  · intro z hz
    rw [(frame hz).self_of_nhds.metric, (h.frame hz.1).metric,
      show a z = _ from e.witness_eq (h.patch_of hz), ← dist_eq_norm]
    exact (f hz).metric
  · intro z hz
    obtain ⟨sl, cd⟩ := h.view hδ (h.sub hz)
    exact ⟨sl, cd, (good hl (h.sub hz)).1⟩
  · intro z hz
    apply w.observe_coarse hz.2 (h.patch_room hz.1) h.aperture
    exact ((e.world_vacuum (h.patch_of hz)).cd_g.differentiableAt (by simp)).sub
      ((h.view hδ (h.sub hz.1)).2.differentiableAt (by decide))
  · intro z hr size hz ht
    exact w.observe_test (h.patch_room hz.1) hr ((size.trans lt).trans_lt hs) ht

end Projects
end Screen

/-!
## Reading with a weld

Finishes the geometric part of Rg3 before the actual continuation
of the future horizon. We've read out the fields, close to the
effective ones, on fixed collars on both sides, with the moment
tests to pass on. Now:

* Recover the past cone by low frame stability, retaining
  the axial transversality available in the effective plan.
* Recover the prescribed physical data on both legs, exactly.
  On the modified part this uses the spatial selector after
  the boost; keeping just the low fields there wouldn't suffice.
* In particular we recover exact Cauchy agreement along the seam
  with the actual cylinder.

The future leg stops with the collar, **not** an actual cone; its
geometry is dealt with separately, using the moment tests.

`Film` is the hypothesis that one side's slab family actually
carries the effective geometry in the specified units. With that
hypothesis we can assemble `Cache`.
-/

open Attach.Door

@[expose] public section

/-- Effective geometry identification for a slab family `v`.

Over the specified triangle (and **through an open margin**) the
background at zero offset agrees exactly with the effective plan.
The perturbed backgrounds also agree where needed for bottom data.
Requirement of exact agreement for Ω is convenient; in particular
all seam perturbation occurs where Ω=1.
-/
structure Film (P : Plan) (sh : Side → Side) (i : Side) (v : ℝ → Slab) (L : Ruler) (δ : ℝ) :
    Prop where
  width : L.W = P.W
  through {z} : z ∈ P.K (sh i) → ∀ᶠ y in 𝓝 z, ∀ ⦃ℓ⦄, |ℓ| ≤ δ →
    (0 ≤ y 0 → L.scale y ∈ (v ℓ).guard) ∧
    (P.c i).Ω y = (v ℓ).Ω (L.scale y) ∧
    (ℓ = 0 ∨ P.R / 3 ≤ rad (sp y) → (P.c i).g y = L.view (v ℓ) y)

end

/-! ## Choosing the observation collar -/

namespace Film

structure Bottom (P : Plan) (i : Side) (y : V 3) : Prop where
  one : rad y ≤ P.R → ∀ᶠ t in 𝓝 y, (P.c i).Ω (tx 0 t) = 1
  static : rad y ∈ Icc (P.R / 3) P.R → P.data i =ᶠ[𝓝 y] Data.schwarzschild P.m
  outer : P.R ≤ rad y → ∀ᶠ t in 𝓝 y,
    (P.c i).Ω (tx 0 t) = (edge P.m P.R).Ω (tx 0 t) ∧
    ((P.c i).Ω (tx 0 t) ≠ 0 →
      P.data i t = Coord.sliceData (edge P.m P.R).physical 0 t)

/-- The film passes through a fixed screen. -/
structure OnScreen (P : Plan) (sh : Side → Side) (i : Side) (v : ℝ → Slab) (n : ℕ) (δ : ℝ)
    (L : Ruler) (S : Screen) : Prop where
  projects : S.Projects L (P.c i) v n δ
  width : L.W = P.W
  covers : P.K (sh i) ⊆ S.U
  regular {z} : z ∈ S.U → (P.c i).Regular 60 0 z
  bottom {y} : tx 0 y ∈ S.U → Bottom P i y
  omega {ℓ z} : |ℓ| ≤ δ → z ∈ S.U → (P.c i).Ω z = (v ℓ).Ω (L.scale z)
  outer {ℓ z} : |ℓ| ≤ δ → z ∈ S.U → P.R / 3 ≤ rad (sp z) →
    (P.c i).g z = L.view (v ℓ) z

lemma ev_imp {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s)
    {x : X} {p : X → Prop} (h : x ∈ s → ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ y in 𝓝 x, y ∈ s → p y := by
  by_cases hx : x ∈ s
  · exact (h hx).mono fun _ hy _ => hy
  · exact (hs.isOpen_compl.eventually_mem hx).mono fun _ hy hy' => (hy hy').elim

lemma Bottom.eventually {P : Plan} {i : Side} {y : V 3} (h : Bottom P i y) :
    ∀ᶠ z in 𝓝 y, Bottom P i z := by
  have c := continuous_rad (n := 3)
  filter_upwards [
    ev_imp (isClosed_le c continuous_const) (fun hr => (h.one hr).eventually_nhds),
    ev_imp (isClosed_Icc.preimage c) (fun hr => (h.static hr).eventually_nhds),
    ev_imp (isClosed_le continuous_const c) (fun hr => (h.outer hr).eventually_nhds)]
    with _ h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

open Metric in
lemma trim (L : Ruler) {K : Set (V 4)} (hK : IsCompact K) {p : V 4 → Prop}
    (h : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, p y) :
    ∃ S : Screen, IsOpen S.U ∧ IsCompact S.C ∧ K ⊆ S.U ∧ 0 < S.ρ ∧
      (∀ z ∈ S.C, ∀ᶠ y in 𝓝 z, p y) ∧
      ∀ ⦃z x⦄, z ∈ S.U → dist x (L.scale z) < S.ρ → L.world x ∈ S.C := by
  have hi : K ⊆ interior {y | p y} :=
    fun _ hz => mem_interior_iff_mem_nhds.mpr (h _ hz)
  obtain ⟨r, hr, hs⟩ := hK.exists_cthickening_subset_open isOpen_interior hi
  have hp := half_pos hr
  refine ⟨⟨thickening (r/2) K, cthickening r K, (r/2) / L.W⟩, isOpen_thickening, hK.cthickening,
    self_subset_thickening hp K, div_pos hp L.w_pos,
    fun _ hz => mem_interior_iff_mem_nhds.mp (hs hz), ?_⟩
  intro z x hz hx
  have hd : dist (L.world x) z < r / 2 := by
    rw [dist_eq_norm, ← L.world_scale z, ← map_sub]
    exact (L.world_le _).trans_lt ((lt_div_iff₀' L.w_pos).mp hx)
  have he : L.world x ∈ thickening (r/2) (thickening (r/2) K) :=
    mem_thickening_iff.mpr ⟨z, hz, hd⟩
  have hf := thickening_thickening_subset _ _ _ he
  rw [add_halves] at hf
  exact thickening_subset_cthickening _ _ hf

end Film

variable {sh : Side → Side}
variable {n k j : ℕ} {δ ℓ τ ε : ℝ} {P : Plan} {i : Side}
variable {zone : Set (V 4)} {g g₁ : Met} {b : Glow} {w : Weld}
variable {v : ℝ → Slab} {L : Ruler} {S : Screen} {F : ℝ → Setup}
variable {z : V 4} {x y : V 3}

namespace Film

lemma bottom (h : P.Kit sh n zone g b) (hy : tx 0 y ∈ P.K (sh i)) :
    Bottom P i y where
  one hr := ((continuous_const.tx continuous_id).tendsto y).eventually ((h.works i).one hy hr)
  static := (h.works i).static
  outer hr := (h.works i).outer ⟨hr, (Plan.tx_mem_K.mp hy).1⟩

lemma onScreen (f : Film P sh i v L δ) (hn : 60 ≤ n) (h : P.Kit sh n zone g b)
    (fam : Slab.Family v n δ) :
    ∃ S, OnScreen P sh i v n δ L S := by
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using fam.pos.le
  have nearK (z) (hz : z ∈ P.K (sh i)) :
      ∀ᶠ y in 𝓝 z, L.scale y ∈ Slab.margin δ ∧
        (P.c i).Regular 60 0 y ∧
        (y 0 = 0 → Bottom P i (sp y)) ∧
        ∀ ⦃ℓ⦄, |ℓ| ≤ δ →
          (0 ≤ y 0 → L.scale y ∈ (v ℓ).guard) ∧
          (P.c i).Ω y = (v ℓ).Ω (L.scale y) ∧
          (ℓ = 0 ∨ P.R / 3 ≤ rad (sp y) → (P.c i).g y = L.view (v ℓ) y) := by
    have hm : L.scale z ∈ Slab.margin 0 := by
      rw [Slab.margin_zero]
      exact (fam.good h0).sub (((f.through hz).self_of_nhds h0).1 hz.1)
    refine Eventually.and (L.scale.continuous.continuousAt.eventually
      (Slab.margin_mem_nhds fam.pos hm)) (Eventually.and
      (((h.works i).effective hz).mono fun _ hy => hy.1.of_le (by exact_mod_cast hn))
      (Eventually.and ?_ (f.through hz)))
    refine ev_imp (isClosed_eq (continuous_apply 0) continuous_const) (fun ht => ?_)
    exact continuous_sp.continuousAt.eventually
      ((bottom h (by rw [← show z 0 = 0 from ht, tx_sp]; exact hz)).eventually)
  obtain ⟨S, op, cp, sub, hp, near, room⟩ := trim L (P.compact_K (sh i)) nearK
  have proj : S.Projects L (P.c i) v n δ := {
    fam := fam
    enough := hn
    op := op
    compact := cp
    aperture := hp
    room := fun hz => room hz
    margin := fun hz => (near _ hz).self_of_nhds.1
    guard := fun hl hz => (near _ hz).mono fun _ hy => (hy.2.2.2 hl).1
    metric := fun hz => (near _ hz).mono fun _ hy => (hy.2.2.2 h0).2.2 (.inl rfl)
    omega := fun hz => ((near _ hz).self_of_nhds.2.2.2 h0).2.1
  }
  have atU := fun z hz => (near z (proj.sub hz)).self_of_nhds.2
  exact ⟨S, proj, f.width, sub, fun hz => (atU _ hz).1,
    fun hy => by simpa using (atU _ hy).2.1 rfl,
    fun hl hz => ((atU _ hz).2.2 hl).2.1,
    fun hl hz hr => ((atU _ hz).2.2 hl).2.2 (.inr hr)⟩

end Film

/-! ## Common leg data, in world coordinates -/

def Plan.mini (P : Plan) (y : V 3) := P.W⁻¹ • y

lemma Plan.ρ_mini (hR : 0 < P.R) (y) : P.ρ (P.mini y) = rad y := by
  rw [ρ, mini, smul_inv_smul₀ (P.W_pos hR).ne']

lemma Plan.continuous_mini (P : Plan) : Continuous P.mini := by unfold mini; fun_prop

namespace Weld

def data (w : Weld) (P : Plan) (i : Side) : Data := fun y =>
  if rad y < P.R / 2 then (w.d i).pullback P.mini y
  else Data.schwarzschild P.m y

def legs (w : Weld) (P : Plan) : Legs :=
  ⟨P.m, P.R, w.data P .future, w.data P .past⟩

lemma inner (w : Weld) (i : Side) (hy : rad y < P.R / 2) :
    w.data P i y = (w.d i).pullback P.mini y := ite_eq_left hy

lemma static (w : Weld) (i : Side) (hy : P.R / 2 ≤ rad y) :
    w.data P i y = Data.schwarzschild P.m y := ite_eq_right (not_lt.mpr hy)

namespace Good

variable [SecondAPI] {s : Setup} (hw : w.Good j P ℓ s zone g₁)
include hw

lemma merged (hx : P.ρ x ∈ Ico (0.7 * P.D) (P.R / 2)) :
    w.d .future x = (w.d .past).flipK x := by
  obtain hl | hl := le_total (2 * P.D) (P.ρ x)
  · exact hw.common ⟨hl, hx.2⟩
  · have hlt : 2 * P.B < P.ρ x :=
      lt_of_lt_of_le (by rw [Plan.D]; linarith only [hw.clean.large]) hx.1
    rw [(hw.seam .future hl).eq_of_nhds, hw.clean.cutData_merge (by decide) hlt]
    exact Data.flipK_congr (hw.seam .past hl).symm.eq_of_nhds

lemma legsCommon (h : P.Kit sh n zone g b) : Common (P.pat ℓ) (w.legs P) where
  mass := h.mass
  room := show 4 * P.D < P.R by linarith only [h.D_lt, h.D_pos]
  join y hy := by
    change w.data P .future y = (w.data P .past).flipK y
    obtain hl | hl := lt_or_ge (rad y) (P.R / 2)
    · rw [inner w _ hl, Data.flipK_congr (inner w _ hl), Data.flipK_pullback]
      exact Data.pullback_congr (hw.merged (by rw [Plan.ρ_mini h.R_pos]; exact ⟨hy, hl⟩))
    · rw [static w _ hl, Data.flipK_congr (static w _ hl)]
      exact Prod.ext rfl (neg_zero (G := Mat 3 3)).symm
  static _ := w.static _

lemma legsSeam (h : P.Kit sh n zone g b) (i : Side) (hy : rad y ≤ 2 * P.D) :
    i.leg (w.legs P) =ᶠ[𝓝 y] Coord.sliceData (i.metric (P.pat ℓ) g₁) 0 := by
  have hr : rad y < P.R / 2 := by linarith only [h.D_lt, h.D_pos, hy]
  have he := (P.continuous_mini.tendsto y).eventually
    (hw.seam i (by rwa [Plan.ρ_mini h.R_pos]))
  rw [show i.leg (w.legs P) = w.data P i from by cases i <;> rfl]
  filter_upwards [he, continuous_rad.continuousAt.eventually (gt_mem_nhds hr)] with t eq ht
  have comp : (fun x => P.W • x) ∘ P.mini = id := funext fun t => smul_inv_smul₀ h.W_pos.ne' t
  have d : DifferentiableAt ℝ P.mini t := by unfold Plan.mini; fun_prop
  rw [inner w _ ht, Data.pullback_congr eq, hw.clean.cutData_resize (by decide),
    ← Data.pullback_comp _ _ d, comp, Data.pullback_id]
  fun_prop

end Good
end Weld

/-! ## Identification of bottom data -/

variable {X : V 4 → Raw} {u : V 4 → Split} {r : Scale}

lemma Ruler.mini_base (hW : L.W = P.W) (y) :
    L.scale (tx 0 y) = tx 0 (P.mini y) := by rw [L.scale_tx, hW, mul_zero, Plan.mini]

/-- Physical data in world units read from the selector on slab spatial fields. -/
lemma Ruler.slice [SecondAPI] [InitialAPI] {Y : Current}
    (hW : L.W = P.W)
    (cd : ContDiffAt ℝ 1 X (L.scale (tx 0 y)))
    (tf : TimeFrame (X (L.scale (tx 0 y))).cof)
    (he : Exact X 0 (L.scale (tx 0 y)) Y)
    (ne : (L.lift X).Ω (tx 0 y) ≠ 0) :
    Coord.sliceData (L.lift X).physical 0 y = (selector (cutSp X 0)).pullback P.mini y := by
  rw [L.lift_Ω] at ne
  rw [L.scale_tx, mul_zero] at cd tf he ne
  have sl : Sliced ((cap X).physical (tx 0 (L.W⁻¹ • y))) :=
    tf.sliced.smul (sq_pos_of_ne_zero (inv_ne_zero ne))
  have m : Coord.IsMetricAt 1 (cap X).physical (tx 0 (L.W⁻¹ • y)) :=
    ⟨(((cd_rawIΩ cd).inv ne).pow _).smul (cd_rawmetric cd),
      .of_forall fun _ => ((isSymm_eta 4).pull _).smul _, sl.det_ne⟩
  have g : (L.lift X).physical = Coord.pullback (resize L.T⁻¹ L.W⁻¹) (cap X).physical :=
    funext fun _ => Cap.pull_physical _ _ one_ne_zero
  rw [g, Resize.sliceData L.it_pos (inv_ne_zero L.w_pos.ne') m sl,
    show P.mini = _ from (by rw [hW]; rfl : P.mini = fun y => L.W⁻¹ • y)]
  exact Data.pullback_congr (selector_cut (cd.differentiableAt one_ne_zero) he tf ne).symm

namespace Film.OnScreen

lemma safe (s : OnScreen P sh i v n δ L S) (hl : |ℓ| ≤ δ) (hy : tx 0 y ∈ S.U) :
    tx 0 (P.mini y) ∈ (v ℓ).guard := by
  rw [← Ruler.mini_base s.width]
  exact s.projects.safe hl ⟨s.projects.sub hy, le_rfl⟩

/-- On the outer collar the original effective data are also
readable by the same formula. -/
lemma background [SecondAPI] [InitialAPI] (s : OnScreen P sh i v n δ L S)
    (hl : |ℓ| ≤ δ) (hy : tx 0 y ∈ S.U) (hr : P.R/3 < rad y)
    (ne : (P.c i).Ω (tx 0 y) ≠ 0) :
    P.data i y = (selector (v ℓ).old).pullback P.mini y := by
  have eq : (P.c i).physical =ᶠ[𝓝 (tx 0 y)] (L.lift (v ℓ).u).physical := by
    filter_upwards [s.projects.op.eventually_mem hy,
      (continuous_rad.comp continuous_sp).continuousAt.eventually
        (le_mem_nhds (by simpa using hr : P.R/3 < rad (sp (tx 0 y))))]
      with z hz hz'
    rw [Cap.physical, Cap.physical, s.omega hl hz, L.lift_Ω, s.outer hl hz hz', L.lift_g]
    rfl
  have sol := s.projects.solves hl (s.projects.sub hy)
  have cd : (1 : ℕ∞ω) ≤ n := by
    exact_mod_cast (show 1 ≤ n from (by decide : 1 ≤ 60).trans s.projects.enough)
  refine (Coord.sliceData_congr eq).trans
    (Ruler.slice s.width (sol.cd.of_le cd) sol.time sol.field ?_)
  rw [L.lift_Ω]
  rwa [s.omega hl hy] at ne

lemma cut_eq {s : Slab} {bot : Slab.Bottom} (back : s.Back bot (k+80) τ r u)
    (agree : ∀ z : V 4, 0 ≤ z 0 → X z = raw u z) (hx : tx 0 x ∈ s.guard) :
    cutSp X 0 =ᶠ[𝓝 x] rawSpAt bot.sp := by
  have c := (back.cd hx).of_le (show (1 : ℕ∞ω) ≤ _ by norm_cast; omega)
  filter_upwards [((continuous_const.tx continuous_id).tendsto x).eventually
    (c.eventually (by decide))] with y hy
  change ContDiffAt ℝ 1 u (tx 0 y) at hy
  rw [cutSp, agree _ le_rfl, raw_spatial (hy.differentiableAt one_ne_zero),
    funext back.init]

section

variable {bg : V 4 → FrameData}
variable (s : OnScreen P sh i (fun a => (F a).slab i) n δ L S)
  (setup : (F ℓ).Good n P ℓ δ zone g b)
  (hl : |ℓ| ≤ δ)
  (back : ((F ℓ).slab i).Back (w.compile P (F ℓ) i) (k+80) τ r u)
  (read : S.Readout L (P.c i) bg ε ((F ℓ).slab i) u k r τ X)

include s hl back read

include setup in
lemma bottomΩ (hy : tx 0 y ∈ S.U) :
    (L.lift X).Ω (tx 0 y) = (P.c i).Ω (tx 0 y) := by
  rw [L.lift_Ω, s.omega hl hy, Ruler.mini_base s.width]
  change (X _).I.Ω = _
  rw [read.agree le_rfl]
  exact congrArg Tcr.Ω ((congrArg SplitSp.I (back.init _)).trans (w.compile_I setup i _))

variable [SecondAPI] [InitialAPI]

lemma slice (hy : tx 0 y ∈ S.U) (ne : (L.lift X).Ω (tx 0 y) ≠ 0) :
    Coord.sliceData (L.lift X).physical 0 y =
      (selector (rawSpAt (w.compile P (F ℓ) i).sp)).pullback P.mini y := by
  obtain ⟨cd, tf, he⟩ := read.field ⟨hy, le_rfl⟩
  exact (Ruler.slice s.width cd tf he ne).trans
    (Data.pullback_congr (selector_congr
      (cut_eq back (fun _ => read.agree) (s.safe hl hy))))

variable (hw : w.Good j P ℓ (F ℓ) zone g₁)
include setup hw

lemma unchanged (hy : tx 0 y ∈ S.U) (hr : P.R/3 < rad y)
    (ne : (L.lift X).Ω (tx 0 y) ≠ 0) :
    Coord.sliceData (L.lift X).physical 0 y = P.data i y := by
  rw [s.slice hl back read hy ne]
  rw [s.bottomΩ setup hl back read hy] at ne
  rw [s.background hl hy hr ne]
  have hn := ((setup.base i).foot (s.safe hl hy)).1
  exact Data.pullback_congr (selector_congr (Compile.raw_outside setup hw i
    (by rwa [Plan.ρ_mini setup.R_pos]) (hn.trans_lt (by norm_num))))

/-- Readback of a quiet leg (before identifying a cone). -/
lemma leg (hj : 8 ≤ j) (h : P.Kit sh n zone g b) :
    Leg k P.m P.R (w.data P i) (L.lift X) (above S.U) := by
  refine ⟨fun hz => read.vacuum hz, h.mass.le,
    by linarith only [h.room, h.D_pos], ?_, ?_⟩
  · intro y hy hr
    have outer : ∀ᶠ z in 𝓝 y, P.R/2 ≤ rad z → P.data i z = Data.schwarzschild P.m z :=
      ev_imp (isClosed_le continuous_const continuous_rad) fun hs =>
        (s.bottom hy.1).static ⟨by
          change P.R/2 ≤ rad y at hs
          linarith only [hs, h.R_pos], hr⟩
    filter_upwards [outer, (s.bottom hy.1).one hr, (continuous_const.tx continuous_id).tendsto y
      (s.projects.op.mem_nhds hy.1)] with z ho one hz
    change tx 0 z ∈ S.U at hz
    have eq := (s.bottomΩ setup hl back read hz).trans one
    have ne := ne_zero_of_eq_one eq
    refine ⟨eq, ?_⟩
    obtain hs | hs := lt_or_ge (rad z) (P.R/2)
    · rw [w.inner i hs, s.slice hl back read hz ne]
      exact Data.pullback_congr (Compile.read_inside setup hw
        ((by decide : 8 ≤ 60).trans s.projects.enough) hj i
        (by rwa [Plan.ρ_mini h.R_pos])).2
    · rw [w.static i hs, s.unchanged setup hl back read hw hz
        (by linarith only [hs, h.R_pos]) ne]
      exact ho hs
  · intro y hy hr
    have hlt : P.R/3 < rad y := by linarith only [hr, h.R_pos]
    filter_upwards [(s.bottom hy.1).outer hr, (continuous_const.tx continuous_id).tendsto y
      (s.projects.op.mem_nhds hy.1), continuous_rad.continuousAt.eventually (lt_mem_nhds hlt)]
      with z ho hz hlt
    change tx 0 z ∈ S.U at hz
    have eq := s.bottomΩ setup hl back read hz
    exact ⟨eq.trans ho.1, fun ne =>
      (s.unchanged setup hl back read hw hz hlt ne).trans (ho.2 (by rwa [← eq]))⟩

end
end Film.OnScreen

/-! ## Filling in the past vertex -/

namespace Plan.Kit

variable {p : V 4} {F₀ : V 4 → ℝ}

lemma beam (p w : V 4) (t : ℝ) : HasDerivAt (fun s : ℝ => p + s • w) w t := by
  simpa using ((hasDerivAt_id' t).smul_const w).const_add p

lemma aim (p w : V 4) : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝 p) :=
  tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (beam p w 0).continuousAt.tendsto)

lemma zoom (h : DifferentiableAt ℝ F₀ p) (w : V 4) :
    Tendsto (fun t : ℝ => t⁻¹ * (F₀ (p + t • w) - F₀ p))
      (𝓝[>] 0) (𝓝 (fderiv ℝ F₀ p w)) := by
  simpa using! (HasFDerivAt.comp_hasDerivAt 0
    (by simpa using h.hasFDerivAt) (beam p w 0)).tendsto_slope_zero_right

lemma second_zero (g₀ : Met) (h : ContDiffAt ℝ 2 F₀ p)
    (hz : fderiv ℝ F₀ p = 0) (w : V 4)
    (vanish : ∀ᶠ t : ℝ in 𝓝[>] 0, F₀ (p + t • w) = 0) :
    bil (Coord.hessian g₀ F₀ p) w w = 0 := by
  let F₁ (q) := fderiv ℝ F₀ q w
  have d₁ : DifferentiableAt ℝ F₁ p :=
    ((h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have v₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, F₁ (p + t • w) = 0 := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr vanish, self_mem_nhdsWithin,
      (aim p w).eventually (h.eventually (by decide))] with t he ht hc
    rw [isOpen_Ioi.nhdsWithin_eq ht] at he
    exact ((hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (beam p w t)).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq he)
  have zo : fderiv ℝ F₁ p w = 0 :=
    tendsto_nhds_unique (zoom d₁ w) (tendsto_const_nhds.congr' <| by
      filter_upwards [v₁] with t ht
      have : F₁ p = 0 := by simp [F₁, hz]
      rw [ht, this, sub_self, mul_zero])
  rw [← zo, fderiv_apply_eq_sum_pd]
  unfold bil
  refine Finset.sum_congr rfl fun i' _ => congrArg (w i' * ·) ?_
  have rep : F₁ = fun q => ∑ j, w j * pd j F₀ q :=
    funext fun q => fderiv_apply_eq_sum_pd _ q _
  rw [rep, pd_fun_sum]
  · unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz' (a) : pd a F₀ p = 0 := by simp [pd, hz]
    rw [pd_const_mul]
    simp [Coord.hessian, hz', mul_comm]
  · exact fun _ _ => ((h.pd (m := 1) _ le_rfl).differentiableAt one_ne_zero).const_mul _

variable (h : P.Kit sh n zone g b) (hi : sh i = .past)
include h hi

lemma fit_past : P.Fit n zone g b i .past :=
  hi ▸ h.works i

variable (hn : 2 ≤ n)
include hn

lemma reg (hp : p ∈ P.K .past) : (P.c i).Regular 2 0 p :=
  ((h.fit_past hi).effective hp).self_of_nhds.1.of_le (by exact_mod_cast hn)

/-- At the vertex the straight boundary chords are null, by the Hessian. -/
lemma ray (w : V 4) (ht : w 0 = -1) (hr : rad (sp w) = 1) :
    bil ((P.c i).g P.vertex) w w = 0 := by
  have a := h.past i hi
  obtain ⟨c,hc,eq⟩ := a.hess
  have vanish : ∀ᶠ t : ℝ in 𝓝[>] 0, (P.c i).Ω (P.vertex + t • w) = 0 := by
    filter_upwards [(aim _ w).eventually ((h.fit_past hi).sign a.vertex),
      Ioc_mem_nhdsGT a.time_pos] with t hs ht'
    have T : (P.vertex + t • w) 0 = 10 * P.R - t := by simp [vertex, ht, sub_eq_add_neg]
    rw [← Real.sign_eq_zero_iff, hs, T, sp_add, vertex, sp_tx, zero_add,
      sp_smul, rad_smul, hr, abs_of_pos ht'.1, mul_one, sub_sub_cancel, sub_self, Real.sign_zero]
    rw [T, finish]
    exact ⟨sub_nonneg.mpr ht'.2, sub_le_self _ ht'.1.le⟩
  have q := second_zero (P.c i).g (h.reg hi hn a.vertex).cd_Ω a.crit w vanish
  rwa [eq, smul_bil, mul_eq_zero_iff_left hc.ne] at q

lemma timelike : bil ((P.c i).g P.vertex) (tx 1 0) (tx 1 0) < 0 := by
  obtain ⟨e,he⟩ : ∃ e : V 3, rad e = 1 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V 3)
    exact ⟨_,rad_dir hx⟩
  let X := tx 0 e
  let T : V 4 := tx 1 0
  have A := h.ray hi hn (X - T) (by simp [X,T]) (by simp [sp_sub,X,T,he])
  have B := h.ray hi hn (-X - T) (by simp [X,T]) (by simp [sp_sub, sp_neg,X,T,he])
  have s := (h.reg hi hn (h.past i hi).vertex).sliced.self_of_nhds
  have pos : 0 < bil ((P.c i).g P.vertex) X X := by
    apply lt_of_not_ge
    intro bad
    have hx : rad (sp X) = 1 := by simp [X,he]
    simp [s.spacelikeTime X bad rfl] at hx
  simp only [bil_sub_left, bil_sub_right, bil_neg_left, bil_neg_right] at A B
  change bil _ T T < 0
  linarith only [A,B,pos]

/-- Moving radially inward increases Ω at the face, even at the bottom.

Indeed take a vector witnessing outflow and subtract a sufficiently large
multiple of the radial vector from it; then going forward stays in K,
so the derivative is nonnegative. -/
lemma radial (hp : p ∈ P.K .past) (hne : p ≠ P.vertex) (ho : (P.c i).Ω p = 0) :
    fderiv ℝ (P.c i).Ω p (tx 0 (sp p - sp P.vertex)) < 0 := by
  rw [vertex, sp_tx, sub_zero]
  have slack : 0 < 10 * P.R - p 0 := by
    have le : p 0 ≤ 10 * P.R := (time_mem hp).2
    refine sub_pos.mpr (le.lt_of_ne fun e => hne ?_)
    have r := hp.2.1
    rw [e, sub_self] at r
    have z : sp p = 0 := by by_contra n; exact (rad_pos_iff.mpr n).not_ge r
    rw [vertex, ← e, ← z, tx_sp]
  let w : V 4 := -((P.c i).g p)⁻¹ 0
  have a := h.past i hi
  have reg := h.reg hi hn hp
  have wt : 0 < w 0 := neg_pos.mpr reg.sliced.self_of_nhds.inv_neg
  have neg : fderiv ℝ (P.c i).Ω p w < 0 := by
    unfold w
    rw [map_neg, neg_lt_zero, fderiv_apply_eq_sum_pd]
    exact (a.scri hp hne ho).1
  let b₀ := (w 0 + rad (sp w)) / (10 * P.R - p 0)
  have hb : 0 < b₀ := div_pos (add_pos_of_pos_of_nonneg wt (rad_nonneg _)) slack
  let u := w - b₀ • tx 0 (sp p)
  have nonneg : 0 ≤ fderiv ℝ (P.c i).Ω p u := by
    apply ge_of_tendsto (zoom (reg.cd_Ω.differentiableAt (by decide)) u)
    filter_upwards [(aim p u).eventually (a.local_iff hp hne),
      Ioc_mem_nhdsGT (one_div_pos.mpr hb)] with t hf ht
    rw [ho, sub_zero]
    refine mul_nonneg (inv_pos.mpr ht.1).le (hf.mp ?_).2
    have T : (p + t • u) 0 = p 0 + t * w 0 := by simp [u]
    refine ⟨T.symm ▸ add_nonneg hp.1 (mul_pos ht.1 wt).le, ?_, by simp⟩
    have s : 0 ≤ 1 - t * b₀ := sub_nonneg.mpr ((le_div_iff₀ hb).mp ht.2)
    have E : sp (p + t • u) = (1 - t * b₀) • sp p + t • sp w := by
      unfold u
      rw [sp_add, sp_smul, sp_sub, sp_smul, sp_tx]
      module
    rw [T,E]
    refine (rad_add_le _ _).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg s, abs_of_pos ht.1]
    apply (add_le_add_left (mul_le_mul_of_nonneg_left hp.2.1 s) _).trans
    have id : b₀ * (10 * P.R - p 0) = _ := div_mul_cancel₀ _ slack.ne'
    exact le_of_eq (by linear_combination -t * id)
  unfold u at nonneg
  rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at nonneg
  exact neg_of_mul_neg_right (nonneg.trans_lt neg) hb.le

lemma axis : AxisStar P.R (P.c i) (P.K .past) P.vertex where
  range := by simpa [vertex] using h.R_pos
  timelike := h.timelike hi hn
  radial := h.radial hi hn

end Plan.Kit

lemma Film.OnScreen.past [AxisStarAPI] (s : OnScreen P sh i v n δ L S)
    (h : P.Kit sh n zone g b) (hi : sh i = .past) :
    ∃ ε > 0, ∀ (d : Data) (c : Cap) (a : V 4 → FrameData) (k : ℕ),
      Leg k P.m P.R d c (above S.U) →
      (∀ ⦃y⦄, tx 0 y ∈ S.U → c.Ω (tx 0 y) = (P.c i).Ω (tx 0 y)) →
      (∀ z ∈ above S.U, (∀ᶠ y in 𝓝 z, FrameAt c a y) ∧
        dist (a z) (L.backdrop (v 0) z) < ε) →
      ∃ K w, Past k P.m P.R d c K w ∧ AxisStar P.R c K w := by
  have covers : P.K .past ⊆ S.U := hi ▸ s.covers
  obtain ⟨ε, hp, ok⟩ := AxisStarAPI.persists (h.past i hi)
    (h.axis hi ((by decide : 2 ≤ 60).trans s.projects.enough))
    (fun _ hz => (s.projects.op.eventually_mem (covers hz)).mono fun _ => s.projects.frame)
    (s.projects.op.mem_nhdsSet.mpr covers)
  refine ⟨ε, hp, ?_⟩
  intro d c a k leg omega f
  have bot (z) (hz : z ∈ S.U) (ht : z 0 = 0) : c.Ω z = (P.c i).Ω z := by
    obtain ⟨y, rfl⟩ : ∃ y, tx 0 y = z := ⟨sp z, by rw [←ht, tx_sp]⟩
    exact omega hz
  obtain ⟨K, w, p, star, sub, bottom⟩ := ok c a bot (fun z hz ht => (f z ⟨hz, ht⟩).1)
    (fun z hz ht => (f z ⟨hz, ht⟩).2)
  refine ⟨K, w, ⟨leg.restrict ?_, p,?_⟩, star⟩
  · intro z hz
    refine ⟨sub hz, ?_⟩
    obtain rfl | hn := eq_or_ne z w
    · exact p.time_pos.le
    · exact ((p.local_iff hz hn).self_of_nhds.mp hz).1
  · intro y
    rw [bottom _ rfl, Plan.tx_mem_K]
    simp

/-! ## Full recovery -/

@[expose] public def Films : Prop :=
  ∀ ⦃sh n P zone g b⦄, 80 ≤ n →
    Plan.Under (n+20) zone g b → Plan.Kit P sh (n+20) zone g b →
    ∃ δ F, Setup.Family F n P δ zone g b ∧
      ∀ i : Side, ∃ L, Film P sh i (fun a => (F a).slab i) L δ

lemma Films.trim (build : Films) (hn : 80 ≤ n) (c : Plan.Under (n+20) zone g b)
    (h : P.Kit sh (n+20) zone g b) :
    ∃ δ F, Setup.Family F n P δ zone g b ∧
      ∀ i : Side, ∃ L S, Film.OnScreen P sh i (fun a => (F a).slab i) n δ L S := by
  obtain ⟨δ, F, fam, film⟩ := build hn c h
  refine ⟨δ, F, fam, fun i => ?_⟩
  obtain ⟨L, ok⟩ := film i
  exact ⟨L, ok.onScreen (by omega) (h.of_le (by omega)) (fam.slabs i)⟩

variable [InitialAPI] [SecondAPI] [CurvatureAPI]
  [BridgeAPI] [EvolutionAPI] [DivAPI] [AxisStarAPI] [Extend]

lemma Film.OnScreen.vertex
    (p : OnScreen P sh i (fun a => (F a).slab i) n δ L S)
    (fam : Setup.Family F n P δ zone g b)
    (h : P.Kit sh n zone g b) (hi : sh i = .past) :
    ∃ θ ∈ Ioc 0 δ, ∀ ⦃τ ℓ j w g₁ k r⦄, τ ≤ θ → |ℓ| ≤ τ → 8 ≤ j →
      Weld.Good w j P ℓ (F ℓ) zone g₁ →
      (∃ v, ((F ℓ).slab i).Back (w.compile P (F ℓ) i) (k + 80) τ r v) →
      ∃ c K v, Past k P.m P.R (w.data P i) c K v ∧ AxisStar P.R c K v := by
  obtain ⟨ε,hε,pole⟩ := p.past h hi
  obtain ⟨θ,hθ,pp⟩ := p.projects.recover hε
  refine ⟨θ,hθ,?_⟩
  rintro τ ℓ j w g₁ k r tp hl hj hw ⟨_,bp⟩
  have hδ := (hl.trans tp).trans hθ.2
  have setup := fam.good hδ
  obtain ⟨Y, pread⟩ := pp tp (hl.trans tp) bp
  obtain ⟨a, frame⟩ := pread.framed
  exact ⟨_, pole _ _ a k (p.leg setup hδ bp pread hw hj h)
    (fun _ hz => p.bottomΩ setup hδ bp pread hz) frame⟩

/-- For geometric realization it remains to construct the effective
closure with the `Film` property. -/
public theorem cache_of_films (build : Films) : Cache := by
  refine ⟨fun h => h.compile, ?_⟩
  intro n P zone g b hn c ready
  obtain ⟨δ,F,fam,trim⟩ := build.trim hn c ready.kit
  have h : P.Kit id n zone g b := ready.kit.of_le (by omega)
  obtain ⟨L, S, p⟩ := trim .past
  obtain ⟨L', S', f⟩ := trim .future
  refine ⟨δ, F, S'.U, fam,⟨f.projects.op, f.covers, f.regular⟩,?_⟩
  intro M hM
  have m : 0 < M⁻¹ := inv_pos.mpr ((by norm_num : (0:ℝ)<2).trans_le hM)
  obtain ⟨θ,hθ,pp⟩ := p.vertex fam h rfl
  obtain ⟨η, hη, ff⟩ := f.projects.recover m
  obtain ⟨τ, hτ, lo⟩ := exists_between (lt_min m (lt_min hθ.1 hη.1))
  rw [lt_min_iff, lt_min_iff] at lo
  have tp := lo.2.1.le
  have tf := lo.2.2.le
  have td := tp.trans hθ.2
  refine ⟨τ,⟨hτ, td⟩,?_⟩
  intro ℓ w j g₁ k hl hj hw r good small both
  have hδ := hl.trans td
  have setup := fam.good hδ
  obtain ⟨u, bf⟩ := both .future
  obtain ⟨X, read⟩ := ff tf (hl.trans tf) bf
  refine ⟨⟨ℓ, w.legs P, L'.lift X, L'.view ((F ℓ).slab .future)⟩, {
    small := hl.trans_lt lo.1
    mass := rfl
    radius := rfl
    common := hw.legsCommon h
    seam := fun i => hw.legsSeam h i
    past := ?_
    future := f.leg setup hδ bf read hw hj h
    bottom := f.bottomΩ setup hδ bf read
    Ω := read.omega
    metric := read.metric
    background := read.ref
    coarse := read.coarse
    test := read.test good small
  }⟩
  obtain ⟨_,_,_,a,_⟩ := pp tp hl hj hw (both .past)
  exact ⟨_,_,_,a⟩

public theorem twinCache_of_films (build : Films) : TwinCache := by
  constructor
  intro n P zone g b hn c ready
  obtain ⟨δ,F,fam,trim⟩ := build.trim hn c ready.kit
  have h : P.Kit _ n zone g b := ready.kit.of_le (by omega)
  obtain ⟨_,_,p⟩ := trim .past
  obtain ⟨_,_,f⟩ := trim .future
  obtain ⟨θ,hθ,pp⟩ := p.vertex fam h rfl
  obtain ⟨η,hη,ff⟩ := f.vertex fam h rfl
  refine ⟨δ,F,fam,fun M hM => ?_⟩
  have m : 0 < M⁻¹ := inv_pos.mpr ((by norm_num : (0:ℝ)<2).trans_le hM)
  obtain ⟨τ, hτ, lo⟩ := exists_between (lt_min m (lt_min hθ.1 hη.1))
  rw [lt_min_iff, lt_min_iff] at lo
  refine ⟨τ,⟨hτ, lo.2.1.le.trans hθ.2⟩,?_⟩
  intro ℓ w j g₁ k hl hj hw r both
  refine ⟨⟨ℓ,w.legs P⟩,
    hl.trans_lt lo.1, rfl, rfl, hw.clean, hw.legsCommon h, ?_, fun i => hw.legsSeam h i⟩
  intro i
  cases i
  · exact pp lo.2.1.le hl hj hw (both .past)
  · exact ff lo.2.2.le hl hj hw (both .future)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
