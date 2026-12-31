module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Road
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FarStability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.GateJets

/-!
# Planning the runway

Choose angular constant A first, by the uniform far estimate.
Once N strips are specified (so we know their width), we can
arrange as strong a bound as necessary in the middle by making
the switch sufficiently early. For any sequence as in `Road` the
estimates transfer uniformly on the compact ramps; use the
tangential block stability on the rest of the tail.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology SmoothBranching.Far
open scoped Matrix.Norms.Elementwise

/-!
## The angular estimate in the far reference

Along a graph `Y = ψ(t)`, with slope ≥ `−Y/2`, the conformal
metric in the stereo chart dominates

  f Y dt² + σ (da − b dt)²

with f positive, σ positive definite. Thus in order to dominate
`‖da‖²` uniformly we want `b = O(√Y)`.

In fact the shift b is `O(Y)` for the reference: it vanishes at
Scri, we have joint C¹ bounds on the metric, and the screen remains
in a compact subset of positive definite matrices. Then in variables
`(√Y dt, da)` this lower bound is uniformly positive definite.
-/

namespace Screen
open scoped _root_.Matrix

def kit (C : ℝ) : Set (Mat 4 4) :=
  Metric.closedBall 0 C ∩
  {m | C⁻¹ ≤ f m ∧ C⁻¹ ≤ (σ m).det ∧ (σ m).PosSemidef}

lemma sigma_cd : ContDiff ℝ 1 σ :=
  contDiff_matrix.mpr fun i j => (entryL i.succ.succ j.succ.succ).contDiff

lemma f_cont : Continuous f :=
  (entryL (0 : Fin 4) (1 : Fin 4)).continuous

variable {C : ℝ} {m : Mat 4 4}

lemma compact : IsCompact (kit C) := by
  have hs := sigma_cd.continuous
  refine (isCompact_closedBall ..).inter_right ?_
  simp only [posSemidef_iff_bil, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_const f_cont).inter
    ((isClosed_le continuous_const hs.matrix_det).inter
    ((isClosed_isSymm.preimage hs).inter (isClosed_iInter fun _ =>
      isClosed_le continuous_const (hs.bil continuous_const continuous_const))))

lemma pos (hc : 0 < C) (hm : m ∈ kit C) : (σ m).PosDef :=
  hm.2.2.2.posDef_iff_det_ne_zero.mpr ((inv_pos.mpr hc).trans_le hm.2.2.1).ne'

lemma shift_lipschitz (hc : 0 < C) : ∃ L, LipschitzOnWith L bsh (kit C) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact fun m hm => ?_
  have cd : ContDiffAt ℝ 1 bsh m := by
    exact ContDiffAt.neg ((sigma_cd.contDiffAt.matrix_inv (pos hc hm).det_ne).matrix_mulVec
      (contDiffAt_pi.mpr fun i => (entryL (1 : Fin 4) i.succ.succ).contDiff.contDiffAt))
  obtain ⟨L, S, hS, h⟩ := cd.exists_lipschitzOnWith
  exact ⟨L, S, mem_nhdsWithin_of_mem_nhds hS, h⟩

/-- Rescaled lower quadratic form. -/
def low (m : Mat 4 4) (b : V 2) (v : V 3) : ℝ :=
  f m * v 0 ^ 2 + bil (σ m) (sp v - v 0 • b) (sp v - v 0 • b)

lemma low_pos (hc : 0 < C) (hm : m ∈ kit C) (b : V 2) {v : V 3}
    (hv : v ≠ 0) : 0 < low m b v := by
  have hp := pos hc hm
  have hf := (inv_pos.mpr hc).trans_le hm.2.1
  rcases eq_or_ne (v 0) 0 with h|h
  · simpa [low, h] using hp.bil_pos (show sp v ≠ 0 from fun he =>
      hv (by rw [← tx_sp v, h, he]; simp))
  exact add_pos_of_pos_of_nonneg (mul_pos hf (sq_pos_of_ne_zero h))
    ((posSemidef_iff_bil.mp hp.posSemidef).2 _)

lemma low_smul (b : V 2) (r : ℝ) (v : V 3) :
    low m b (r • v) = r ^ 2 * low m b v := by
  rw [low, low, Pi.smul_apply, smul_eq_mul, mul_smul, sp_smul, ← smul_sub, bil_smul_smul]
  ring

lemma low_cont : Continuous (fun p : Mat 4 4 × V 2 × V 3 => low p.1 p.2.1 p.2.2) := by
  have h : Continuous (fun p : Mat 4 4 × V 2 × V 3 => p.2.2 0) := by fun_prop
  have k := (continuous_sp.comp continuous_snd.snd).sub (h.smul continuous_snd.fst)
  exact ((f_cont.comp continuous_fst).mul (h.pow 2)).add
    ((sigma_cd.continuous.comp continuous_fst).bil k k)

lemma uniform (hc : 0 < C) (B : ℝ) :
    ∃ q > 0, ∀ m ∈ kit C, ∀ b, ‖b‖ ≤ B →
      ∀ v ≠ 0, q * ‖sp v‖ ^ 2 < low m b v := by
  have he : ∀ᶠ q in 𝓝 (0 : ℝ), ∀ p ∈ kit C ×ˢ
      Metric.closedBall 0 B ×ˢ Metric.sphere 0 1,
      q * ‖sp p.2.2‖ ^ 2 < low p.1 p.2.1 p.2.2 := by
    refine eventually_forall_compact (compact.prod
      ((isCompact_closedBall ..).prod (isCompact_sphere ..))) fun p hp => ?_
    have hs : Continuous (fun p : Mat 4 4 × V 2 × V 3 => ‖sp p.2.2‖ ^ 2) :=
      (continuous_sp.comp continuous_snd.snd).norm.pow 2
    exact (tendsto_fst.mul ((hs.tendsto p).comp tendsto_snd)).eventually_lt
      ((low_cont.tendsto p).comp tendsto_snd) ((zero_mul _).trans_lt
        (low_pos hc hp.1 _ (ne_zero_of_norm_one (by simpa using hp.2.2))))
  have hp : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < q := self_mem_nhdsWithin
  obtain ⟨q, hq, e⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨q, hq, fun m hm b hb v hv => ?_⟩
  obtain ⟨r, hr, hv⟩ := exists_pos_smul_unit hv
  rw [← mul_lt_mul_iff_right₀ (pow_pos hr 2), mul_left_comm _ q, ← mul_pow,
    ← norm_smul_of_nonneg hr.le, ← sp_smul, ← low_smul]
  exact e (m, b, r • v) ⟨hm, by simpa, by simpa⟩

lemma tilt_low {q Y d : ℝ} (h : Shape m Y) (hY : 0 < Y)
    (hd : -(Y/2) ≤ d)
    (hl : ∀ v ≠ 0, q * ‖sp v‖ ^ 2 < low m ((√Y)⁻¹ • bsh m) v) :
    Tilt q d m := by
  have hp := Real.sqrt_pos.mpr hY
  intro v hv
  have hw : tx (√Y * v 0) (sp v) ≠ 0 := by
    intro he
    have hs : sp v = 0 := by simpa using congrArg sp he
    have ht : v 0 = 0 := (mul_eq_zero.mp (congrFun he 0)).resolve_left hp.ne'
    exact hv (by rw [← tx_sp v, hs, ht]; simp)
  have l := hl _ hw
  rw [sp_tx, low, tx_zero, sp_tx, ← mul_smul, mul_right_comm,
    mul_inv_cancel₀ hp.ne', one_mul, mul_pow, Real.sq_sqrt hY.le] at l
  refine l.trans_le ?_
  rw [h.bil_eq, form, slope, tx_zero, sp_tx]
  change _ ≤ f m * (v 0 * (d * v 0 + Y * v 0) + (d * v 0 + Y * v 0) * v 0) + _
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ h.f_pos.le) le_rfl
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (v 0))]

lemma fiber {k : ℕ} (hk : 1 ≤ k) {K : V 4 → Mat 4 4} {U : ℝ} {z : V 3}
    (hc : 0 < C)
    (bounds : ∀ Y ∈ Ico 0 U,
      RefBoundsAt k K (tx Y z) C ∧
      Shape (K (tx Y z)) Y ∧
      ContDiffAt ℝ k K (tx Y z))
    {L} (hL : LipschitzOnWith L bsh (kit C)) {Y : ℝ} (hy : Y ∈ Ioo 0 U) :
    K (tx Y z) ∈ kit C ∧
      ‖(√Y)⁻¹ • bsh (K (tx Y z))‖ ≤ L * C * √U := by
  have mem y (hy : y ∈ Ico 0 U) : K (tx y z) ∈ kit C := by
    obtain ⟨b, h, _⟩ := bounds y hy
    exact ⟨mem_closedBall_zero_iff.mpr ((norm_le_jnorm ..).trans b.jet),
      b.lapse, b.det, h.posDef.posSemidef⟩
  have h0 : (0 : ℝ) ∈ Ico 0 U := ⟨le_rfl, hy.1.trans hy.2⟩
  have hy' : Y ∈ Ico 0 U := ⟨hy.1.le, hy.2⟩
  refine ⟨mem Y hy', ?_⟩
  have shift := hL.dist_le_mul _ (mem Y hy') _ (mem 0 h0)
  rw [(bounds 0 h0).1.shift rfl, dist_zero_right, dist_eq_norm] at shift
  have diff y (h : y ∈ Ico 0 U) :=
    ((bounds y h).2.2.of_le (by exact_mod_cast hk)).differentiableAt one_ne_zero
  have pd_le y (h : y ∈ Ico 0 U) : ‖pd 0 K (tx y z)‖ ≤ C := by
    unfold pd
    refine ((fderiv ℝ K (tx y z)).le_opNorm _).trans ?_
    simpa [Pi.norm_single] using! (fderiv_le_jnorm hk).trans (bounds y h).1.jet
  have d := (convex_Ico (0 : ℝ) U).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y h => (hasDerivAt_tx_left (diff y h)).hasDerivWithinAt)
    pd_le h0 hy'
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos hy.1] at d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.2.le) (by positivity))
  rw [norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ (Real.sqrt_pos.mpr hy.1)]
  refine shift.trans ?_
  rw [mul_left_comm, ← sq, Real.sq_sqrt hy.1.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left d (by positivity)

variable {k : ℕ} {U T : ℝ} {h : V 4 → Mat 4 4}

lemma conformal (hk : 1 ≤ k) (hr : Ref k h U T) :
    ∃ q > 0, ∀ b (p : V 3), p 0 < T → ‖sp p‖ ≤ 2 →
      ∀ Y ∈ Ioo 0 U, ∀ d, -(Y/2) ≤ d →
        Tilt q d (localMetric b h (tx Y p)) := by
  obtain ⟨C, hc, bounds⟩ := hr.bounds
  obtain ⟨L, hL⟩ := shift_lipschitz hc
  obtain ⟨q, hq, low⟩ := uniform hc (L * C * √U)
  refine ⟨q, hq, fun b p hp ha Y hy d hd => ?_⟩
  have data (x : ℝ) (hx : x ∈ Ico 0 U) :
      RefBoundsAt k (localMetric b h) (tx x p) C ∧
      Shape (localMetric b h (tx x p)) x ∧
      ContDiffAt ℝ k (localMetric b h) (tx x p) := by
    have ht : t (stereo b (tx x p)) < T := by rw [t_stereo]; exact hp
    have hn := sp_stereo_ne_zero b (tx x p)
    exact ⟨bounds b _ hx hp (by rw [sp_tx]; exact ha.trans_lt (by norm_num)),
      dn_iff_shape.mp (hr.dn _ hn hx ht), cd_localMetric (hr.cd _ hn hx ht)⟩
  obtain ⟨mem, ble⟩ := fiber hk hc data hL hy
  exact tilt_low (data Y ⟨hy.1.le, hy.2⟩).2.1 hy.1 hd (low _ mem _ ble)

/-- Choose the inverse angular constant uniformly before knowing
the band scale `ε`, assuming disk radius `c * ε` and
`y ≤ K * ε`. -/
theorem physical (hk : 1 ≤ k) (hr : Ref k h U T)
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ A > 0, ∀ b (p : V 3), p 0 < T → ‖sp p‖ ≤ 2 →
      ∀ Y ∈ Ioo 0 U, ∀ d, -(Y/2) ≤ d →
        ∀ ε, Real.exp (p 0) * Y ≤ K * ε →
          Tilt (((A * (c * ε)) ^ 2)⁻¹) d (localMetric b (phys h) (tx Y p)) := by
  obtain ⟨q, hq, tilt⟩ := conformal hk hr
  refine ⟨K / (√q * c), by positivity, fun b p hp ha Y hy d hd ε he => ?_⟩
  have hpos := mul_pos (Real.exp_pos (p 0)) hy.1
  rw [localMetric, Coord.pullback, phys, y_stereo, smul_pull]
  refine ((tilt b p hp ha Y hy d hd).smul (sq_pos_of_pos (inv_pos.mpr hpos))).mono ?_
  calc
    _ = ((K * ε)⁻¹) ^ 2 * q := by
      have : K / (√q * c) * (c * ε) = K * ε / √q := by field_simp
      rw [this, div_pow, Real.sq_sqrt hq.le, inv_div, div_eq_inv_mul, inv_pow]
    _ ≤ _ := by
      have := hpos.trans_le he
      gcongr

end Screen

/-!
## The angular estimate at the middle end

On stereo bands the reference metric divided by `R² = exp(-2t)`
tends to a sliced limit. By openness this controls the angular
metric with any requested constant out the entire spatial end, for
all sufficiently shallow graphs.

Include stability under small additive errors to the spatial
block (in Cartesian coordinates). Under the normalized end
scaling that error scales with no weight. For horizontal planes
this covers any perturbation uniformly small on that block alone,
as needed at the launch tail.
-/

open SmoothBranching.Middle

namespace Spatial
open scoped _root_.Matrix

def plus (g : Met) (E : Mat 3 3) : Met :=
  fun x => g x + pull E (sliceIncl 3)ᵀ

lemma plus_zero (g : Met) : plus g 0 = g := by
  funext x
  simp [plus, pull]

lemma scale_plus {R : ℝ} (hr : 0 < R) (g : Met) (E : Mat 3 3) :
    scale R (plus g E) = plus (scale R g) E := by
  have e : (sliceIncl 3)ᵀ * D R = R • (sliceIncl 3)ᵀ := by
    ext i j
    rw [D, Matrix.mul_diagonal, mul_comm]
    cases j using Fin.cases with
    | zero => simp [sliceIncl_apply_zero]
    | succ => rfl
  funext x
  rw [scale_apply, plus, add_pull, ← pull_mul, e, pull_smul, smul_add,
    inv_smul_smul₀ (pow_ne_zero _ hr.ne'), plus, scale_apply]

lemma trace_plus (g : Met) (E : Mat 3 3) (x : V 4) :
    sliceMetric (plus g E x) = sliceMetric (g x) + E := by
  rw [plus]
  change sliceMetric (g x) + sliceMetric (pull E (sliceIncl 3)ᵀ) = _
  rw [sliceMetric_pull, sliceIncl_transpose_mul_self, pull_one]

lemma scale_local (g : Met) (b : Bool) (u r : ℝ) (a : V 2) :
    localMetric b (scale (Real.exp (-r)) g) (tx u (tx 0 a)) =
      (Real.exp (-r) ^ 2)⁻¹ • localMetric b g (tx u (tx r a)) := by
  have e : shift (Real.exp (-r)) (tx u (tx 0 a)) = tx u (tx r a) := by
    rw [← tx_sp (shift _ _), shift_zero, tx_zero, ← tx_sp (sp (shift _ _)), shift_ang,
      sp_tx, sp_tx]
    congr 2
    change shift _ _ 1 = _
    rw [shift_one, Real.log_exp]
    change 0 - _ = _
    ring
  rw [← e, ← Function.comp_apply (f := localMetric b g),
    ← local_cloth (Real.exp_pos _) b g]
  rw [localMetric, Coord.pullback, scale, Pi.smul_apply, smul_pull]
  rfl

lemma unscale (g : Met) (b : Bool) (u r : ℝ) (a : V 2)
    {q d : ℝ} {E : Mat 3 3}
    (h : Tilt ((Real.exp (-r) ^ 2)⁻¹ * q) d
      (localMetric b (plus (scale (Real.exp (-r)) g) E) (tx u (tx 0 a)))) :
    Tilt q d (localMetric b (plus g E) (tx u (tx r a))) := by
  rw [← scale_plus (Real.exp_pos _), scale_local] at h
  have hp := pow_pos (Real.exp_pos (-r)) 2
  simpa [mul_inv_cancel_left₀ hp.ne', smul_smul, mul_inv_cancel₀ hp.ne'] using h.smul hp

variable {B : SmoothBranching.Middle.Base} {k : ℕ} {g₀ : Met}

lemma estimate (he : B.End 1 k g₀) (q : ℝ) :
    ∀ᶠ x in atBot ×ˢ 𝓝 (0 : ℝ × Mat 3 3),
      ∀ b, ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V 2) 2),
        Tilt q x.2.1 (localMetric b (plus B.gm x.2.2) (tx z.1 (tx x.1 z.2))) := by
  obtain ⟨ε, hε, tends, sliced⟩ := he.limit
  let l := (atBot : Filter ℝ) ×ˢ 𝓝 (0 : ℝ × Mat 3 3)
  refine eventually_all.mpr fun b => ?_
  refine eventually_forall_compact (isCompact_Icc.prod (isCompact_closedBall ..)) ?_
  intro z hz
  let f : ℝ × V 2 → V 4 := fun w => tx w.1 (tx 0 w.2)
  have hf : Continuous f :=
    continuous_fst.tx (continuous_const.tx continuous_snd)
  have hs : stereo b (f z) ∈ coneSlab 1 ε :=
    ⟨period_subset hε hz.1, sp_stereo_ne_zero _ _⟩
  have ht : Tilt 0 0 (localMetric b (plus g₀ 0) (f z)) :=
    (plus_zero g₀).symm ▸ Tilt.zero (sliced _ hs)
  have tr : Tendsto (fun i => Real.exp (-i.1.1)) (l ×ˢ 𝓝 z) atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.comp (tendsto_fst.comp tendsto_fst))
  have tq := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tr)).mul_const q
  rw [zero_mul] at tq
  have tz := (hf.tendsto z).comp (tendsto_snd (f := l))
  have tg := ((tends _ hs).reindex tr).tendsto_apply
    (((contDiff_stereo (k := 0) b).continuous.tendsto _).comp tz)
  have terr : Tendsto (fun i => i.1.2) (l ×ˢ 𝓝 z) (𝓝 0) :=
    tendsto_snd.comp tendsto_fst
  exact (ht.eventually_local tq terr.fst_nhds tz
    (tg.add (terr.snd_nhds.pull tendsto_const_nhds))).mono fun i h =>
      unscale B.gm b i.2.1 i.1.1 i.2.2 h

/-- Given a target angular bound, there is a small tolerance and an
early cutoff. Beyond that cutoff:
* All planes in the reference shallower than the tolerance meet
  the target.
* At slope zero it suffices that the spatial block be within the
  tolerance of the reference.
-/
theorem tail (he : B.End 1 k g₀) (q : ℝ) :
    ∃ δ > 0, ∃ t : ℝ, ∀ b (z : V 4),
      z 0 ∈ Icc 0 1 → z 1 ≤ t → ‖sp (sp z)‖ ≤ 2 →
      (∀ d, |d| ≤ δ → Tilt q d (localMetric b B.gm z)) ∧
      (∀ g : Met,
        ‖sliceMetric (g (stereo b z)) - sliceMetric (B.gm (stereo b z))‖ ≤ δ →
        Tilt q 0 (localMetric b g z)) := by
  obtain ⟨s, hs, v, hv, h⟩ := mem_prod_iff.mp (estimate he q)
  obtain ⟨t, ht⟩ := eventually_atBot.1 hs
  obtain ⟨δ, hδ, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  refine ⟨δ, hδ, t, fun b z hy hr ha => ?_⟩
  have hz : tx (z 0) (tx (z 1) (sp (sp z))) = z := by
    change tx (z 0) (tx (sp z 0) (sp (sp z))) = z
    rw [tx_sp, tx_sp]
  have edge (d : ℝ) (hd : |d| ≤ δ) (E : Mat 3 3) (hE : ‖E‖ ≤ δ) :
      Tilt q d (localMetric b (plus B.gm E) z) := by
    rw [← hz]
    exact @h (z 1, d, E) ⟨ht _ hr,
      sub (mem_closedBall_zero_iff.mpr (max_le hd hE))⟩
      b (z 0, _) ⟨hy, mem_closedBall_zero_iff.mpr ha⟩
  constructor
  · intro d hd
    simpa only [plus_zero] using edge d hd 0 (by simpa using hδ.le)
  · intro g hg
    exact (edge 0 (by simpa using hδ.le) _ hg).trace (by rw [trace_plus]; abel)

end Spatial

/-! ## Planning -/

open SmoothBranching.World

variable {B : SmoothBranching.Middle.Base} [Wedges]

lemma Ground.labels (h : Ground B) :
    ∃ T : ℝ, ∀ z, z ≠ 0 → L z ≤ T →
      B.A z < B.last ∧ B.Z z = z ∧ 1 / 4 < radClock z := by
  obtain ⟨_, _, he⟩ := h.tail
  obtain ⟨r, hr⟩ := he.mark
  obtain ⟨a, ha⟩ := (h.geom.radial.compact B.last).bddAbove_image continuous_rad.continuousOn
  obtain ⟨d, hd⟩ := (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop
    (max a (max r (radiusAt (1/4)))))).exists
  refine ⟨-d, fun z hz hl => ?_⟩
  have ge := (Real.le_log_iff_exp_le (rad_pos_iff.mpr hz)).mp (neg_le_neg_iff.mp hl)
  obtain ⟨h₁, h₂, h₃⟩ : a < rad z ∧ r < rad z ∧ radiusAt (1/4) < rad z := by
    simpa using lt_of_lt_of_le hd ge
  exact ⟨lt_of_not_ge fun hh => h₁.not_ge (ha (mem_image_of_mem _ hh)),
    hr z h₂,
    lt_of_not_ge fun hh => h₃.not_ge ((radClock_le_iff (by norm_num)).mp hh)⟩

namespace Design

variable {P : Design} {R : ℕ → Row B}

lemma mid_test (ok : P.Ok B) (ref : P.MidTest B.gm) (road : Road R) :
    ∀ᶠ n in atTop, P.MidTest (R n).m := by
  unfold MidTest
  refine eventually_all.mpr fun b => ?_
  let K : Set (V 4) :=
    {z | z 0 ∈ Icc 0 1 ∧ sp z ∈ cylinder P.e P.s}
  have hK : IsCompact K := compact_tx isCompact_Icc (compact ..)
  suffices ∀ᶠ n in atTop, ∀ p ∈ K ×ˢ Icc (-P.δ) P.δ,
      Tilt P.q p.2 (localMetric b (R n).m p.1) from
    this.mono fun _ h z hy ht ha d hd => h (z, d) ⟨⟨hy, ht, ha⟩, abs_le.mp hd⟩
  refine eventually_forall_compact (hK.prod isCompact_Icc) ?_
  rintro ⟨z, d⟩ ⟨⟨hy, ht, ha⟩, hd⟩
  have mem : stereo b z ∈ B.box 1 B.last :=
    ⟨hy, (ok.labels _ (sp_stereo_ne_zero b z)
      (by rw [← t_eq_L, t_stereo]; exact ht.2)).1⟩
  exact (ref b z hy ht ha d (abs_le.mpr hd)).eventually_local
    tendsto_const_nhds tendsto_snd.snd_nhds tendsto_snd.fst_nhds
    (((road.mid _ mem).reindex tendsto_fst).tendsto_apply
      (((contDiff_stereo (k := 0) b).continuous.tendsto z).comp tendsto_snd.fst_nhds))

lemma far_test (ok : P.Ok B) (ref : P.FarTest B (phys B.h)) (road : Road R) :
    ∀ᶠ n in atTop, P.FarTest B (R n).far := by
  let K := cylinder P.s B.last
  have : CompactSpace K := isCompact_iff_compactSpace.mp (compact ..)
  let τ : K → ℝ := fun p => p.val 0
  have ct : Continuous τ := (continuous_apply _).comp continuous_subtype_val
  let z : K → V 4 := fun p => tx (P.Y (τ p)) p
  have cz : Continuous z :=
    (ok.ramps.cd_Y.continuous.comp ct).tx continuous_subtype_val
  have mem (p : K) : P.gf p ∈ corridor B :=
    ⟨graph.sp_ne _ _ _, ok.ramps.val_Y (τ p),
      (graph.t ..).trans_le p.property.1.2⟩
  suffices ∀ᶠ n in atTop, ∀ p ∈ @univ K,
      Tilt P.q (deriv P.Y (τ p)) (localMetric P.band.b (R n).far (z p)) from
    this.mono fun _ h p hp ha => h ⟨p, hp, ha⟩ trivial
  refine eventually_forall_compact isCompact_univ fun p _ => ?_
  have t : Tendsto (fun p : K => P.gf p) (𝓝 p) (𝓝[corridor B] (P.gf p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(((graph.cd ok.ramps.cd_Y).continuous).comp
      continuous_subtype_val).tendsto p, .of_forall mem⟩
  have t₁ := t.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have tg := (road.far _ (mem p)).comp (tendsto_fst.prodMk t₁)
  exact (ref p p.property.1 p.property.2).eventually_local tendsto_const_nhds
    ((((ok.ramps.cd_Y.continuous_deriv le_rfl).comp ct).tendsto p).comp tendsto_snd)
    ((cz.tendsto p).comp tendsto_snd)
    tg

lemma held (ok : P.Ok B) (road : Road R) :
    ∀ᶠ n in atTop, ∀ p ∈ P.band.domain, P.s ≤ p 0 → P.gf p ∈ (R n).retained := by
  let K := cylinder Wedges.T B.last ∩ P.band.domain
  have room : ∀ᶠ n in atTop, ∀ p ∈ K, P.gf p ∈ (R n).retained := by
    refine eventually_forall_compact
      ((compact ..).inter_right P.band.toBands.isClosed_domain) fun p hp => ?_
    have hp' : P.gf p ∈ P.band.room := by
      unfold gf graph
      rw [ok.ramps.late hp.1.1.1]
      exact ok.band.out hp.2
    exact (tendsto_fst.prodMk (((graph.cd ok.ramps.cd_Y).continuous.tendsto p).comp
      tendsto_snd)).eventually (road.wedges.room P.N _ hp')
  filter_upwards [road.wedges.tail, room] with n kn rn p hp _
  rcases lt_or_ge (p 0) Wedges.T with h|h
  · exact kn _ (graph.sp_ne _ _ _) (ok.ramps.val_Y _) ((graph.t ..).trans_lt h)
  · obtain ⟨i, ht, ha⟩ := hp
    exact rn p ⟨⟨⟨h, ht.trans (ok.band.starts i).2.le⟩,
      ok.band.bound i _ ha⟩, i, ht, ha⟩

public theorem plan (ground : Ground B) :
    ∃ A > 0, ∀ N, ∃ P : Design, P.N = N ∧ P.A = A ∧ P.Ok B ∧
      ∀ R : ℕ → Row B, Road R → ∀ᶠ n in atTop, P.Clear (R n) := by
  obtain ⟨_, _, _, hk, hG, hl, hr⟩ := ground.ref
  obtain ⟨A, hA, far⟩ := Screen.physical (by omega) hr ground.wedges.pos (Real.exp_pos B.last)
  refine ⟨A, hA, fun N => ?_⟩
  obtain ⟨_, _, he⟩ := ground.tail
  obtain ⟨δ, hδ, t₀, mid⟩ := Spatial.tail he (((A * (Wedges.wedge N).r)^2)⁻¹)
  obtain ⟨t₁, lab⟩ := ground.labels
  obtain ⟨r, r_ok, rs⟩ := Ramp.make (ground.wedges.ok N).scale Wedges.T hδ (min t₀ t₁)
  let P : Design := ⟨r, N, A, δ⟩
  obtain ⟨h₀, h₁⟩ : P.s < t₀ ∧ P.s < t₁ := lt_min_iff.mp rs
  have ok : P.Ok B := ⟨ground, r_ok, hA, fun z hz ht => lab z hz (ht.trans h₁.le)⟩
  have mt : P.MidTest B.gm :=
    fun b z hy ht ha => (mid b z hy (ht.2.trans h₀.le) ha).1
  have ft : P.FarTest B (phys B.h) := by
    intro p hp ha
    rw [Design.q, ok.band.radius]
    have hv := ok.ramps.val_Y (p 0)
    refine far _ p (hp.2.trans_lt hl) ha _ ⟨hv.1, hv.2.trans_lt hG⟩ _
      (ok.ramps.slope_Y _) _ ?_
    simpa only [ok.ramps.late ground.wedges.early.le] using ok.ramps.mono.monotone hp.2
  refine ⟨P, rfl, rfl, ok, fun R road => ?_⟩
  filter_upwards [road.ok, mid_test ok mt road, road.tail δ hδ, far_test ok ft road,
    road.wedges.tail, held ok road] with n on mn tn fn en rn
  refine ⟨ok, on, mn, ?_, fn, en, rn⟩
  intro b z hy ht ha
  have hs := (ht.trans ok.ramps.left).le
  obtain ⟨hA, _, hclock⟩ := ok.labels _ (sp_stereo_ne_zero b z)
    (by rw [← t_eq_L, t_stereo]; exact hs)
  have e := tn _ hA hclock
  have hzero : stereo b z 0 = 0 := hy
  rw [← hzero, tx_sp] at e
  exact (mid b z (by simp [hy]) (hs.trans h₀.le) ha).2 _ e

end Design

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway
