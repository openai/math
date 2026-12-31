module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Push-up

We prove push-up from a directional modulus condition in charts
(`PushOn.of_direction`), in particular in C¹. This criterion is
shaped to apply at the rough conformal edge. We also give a general local
to global principle for push-up. Together this provides `PushAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
noncomputable section

/-!
## The local shift

For a metric in coordinates, we construct local near-identity C¹ maps
(strict on cones) shifting points slightly to the past, or slightly
to the future. A single directional modulus condition covers C¹
(indeed, locally Lipschitz) and the rough conformal edge. This adapts
the past shift in W4b of the black-hole formation manuscript; instead
of a path ODE with integrable coefficient, use the singular optic
variable directly to choose the displacement as a function of position.

The directional estimate tests the metric *on causal vectors* and along
a single timelike direction. It allows an extra term in which sensitivity
scales like `1/√|y|`, multiplied by speed towards decreasing `y`. This
is precisely compensated by including, in the shift speed, the derivative
of a (cut off) square root.
-/

section

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

/-- Local directional control sufficient for push-up. -/
@[expose] public def DirectionAt (g : Lor (flat 4)) (a : V 4) : Prop :=
  ∃ (e : V 4) (y : V 4 →L[ℝ] ℝ) (C : ℝ), g.time a e ∧ 0 < C ∧
    ∀ᶠ p : V 4 × ℝ in 𝓝 (a, 0), ∀ v : V 4, g.causal p.1 v → ‖v‖ = 1 →
      y v ≤ 0 ∧ bil (g.mat (p.1 + p.2 • e)) v v ≤
        C * |p.2| * (1 + (-y v) / √(|y p.1| + |p.2|))

namespace Shift
open Cone.Extensions SmoothBranching.Extensions

variable {ε t : ℝ}

/-- Regularized primitive of the inverse square root of absolute value. -/
@[expose] public def root (ε t : ℝ) : ℝ :=
  if 0 ≤ t then 2 * (√(t + ε) - √ε) else 2 * (√ε - √(-t + ε))

public lemma continuous_root : Continuous (fun z : ℝ × ℝ => root z.1 z.2) := by
  unfold root
  apply Continuous.if_le _ _ continuous_const continuous_snd
  · intro z h; rw [← h, neg_zero, zero_add, sub_self]
  · fun_prop
  · fun_prop

public lemma deriv_root (h : |t| + ε ≠ 0) : HasDerivAt (root ε) (√(|t| + ε))⁻¹ t := by
  have left (ht : t ≤ 0) : HasDerivWithinAt (root ε) (√(|t| + ε))⁻¹ (Iic 0) t := by
    have eq {x : ℝ} (hx : x ≤ 0) : root ε x = 2 * (√ε - √(-x + ε)) := by
      rcases hx.eq_or_lt with rfl | lt
      · simp [root]
      · exact ite_eq_right lt.not_ge
    rw [abs_of_nonpos ht] at h ⊢
    rw [show (√(-t + ε))⁻¹ = 2 * -(-1 / (2 * √(-t + ε))) by ring]
    have d := ((((hasDerivAt_id' t).neg.add_const ε).sqrt h).const_sub √ε).const_mul 2
    exact d.hasDerivWithinAt.congr (fun _ hx => eq hx) (eq ht)
  have right (ht : 0 ≤ t) : HasDerivWithinAt (root ε) (√(|t| + ε))⁻¹ (Ici 0) t := by
    rw [abs_of_nonneg ht] at h ⊢
    rw [show (√(t + ε))⁻¹ = 2 * (1 / (2 * √(t + ε))) by ring]
    have d := ((((hasDerivAt_id' t).add_const ε).sqrt h).sub_const √ε).const_mul 2
    exact d.hasDerivWithinAt.congr (fun _ hx => ite_eq_left hx) (ite_eq_left ht)
  rcases lt_trichotomy t 0 with lt | eq | gt
  · exact (left lt.le).hasDerivAt (Iic_mem_nhds lt)
  · exact ((left eq.le).union (right eq.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (right gt.le).hasDerivAt (Ici_mem_nhds gt)

lemma cd_root (h : 0 < ε) : ContDiff ℝ 1 (root ε) := by
  have hd (t : ℝ) := deriv_root (show |t| + ε ≠ 0 by positivity)
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
  rw [funext fun t => (hd t).deriv]
  exact (continuous_id.abs.add continuous_const).sqrt.inv₀ (fun t => by dsimp; positivity)

structure Profile where
  a : V 4
  e : V 4
  τ : V 4 →L[ℝ] ℝ
  y : V 4 →L[ℝ] ℝ
  A : ℝ

namespace Profile
variable (p : Profile) (s : ℝ)

/-- The weight is steepest near `y = 0`. -/
def weight (ε : ℝ) (x : V 4) : ℝ := p.A * (p.τ x - root ε (p.y x))

/-- Scalar displacement (`s = ±1`). -/
def d (s ε : ℝ) (x : V 4) : ℝ :=
  ε * (2 * s + (p.weight ε x - p.weight 0 p.a))

/-- The deformation map. -/
def F (s ε : ℝ) (x : V 4) : V 4 := x + p.d s ε x • p.e

lemma continuous_weight : Continuous (fun z : V 4 × ℝ => p.weight z.2 z.1) :=
  continuous_const.mul ((p.τ.continuous.comp continuous_fst).sub
    (continuous_root.comp (continuous_snd.prodMk (p.y.continuous.comp continuous_fst))))

lemma continuous_d : Continuous (fun z : V 4 × ℝ => p.d s z.2 z.1) :=
  continuous_snd.mul (continuous_const.add (p.continuous_weight.sub continuous_const))

lemma continuous_F : Continuous (fun z : V 4 × ℝ => p.F s z.2 z.1) :=
  continuous_fst.add ((p.continuous_d s).smul continuous_const)

lemma cd_F (h : 0 < ε) : ContDiff ℝ 1 (p.F s ε) := by
  have hw : ContDiff ℝ 1 (p.weight ε) :=
    contDiff_const.mul (p.τ.contDiff.sub ((cd_root h).comp p.y.contDiff))
  have hd := hw.sub (contDiff_const (c := p.weight 0 p.a))
  exact contDiff_id.add ((contDiff_const.mul (contDiff_const.add hd)).smul contDiff_const)

lemma deriv_F (h : 0 < ε) (x v : V 4) :
    fderiv ℝ (p.F s ε) x v =
      v + (ε * (p.A * (p.τ v + (-p.y v) / √(|p.y x| + ε)))) • p.e := by
  let L := p.τ - (√(|p.y x| + ε))⁻¹ • p.y
  have hr := deriv_root (show |p.y x| + ε ≠ 0 by positivity)
  have hw : HasFDerivAt (p.weight ε) (p.A • L) x :=
    (p.τ.hasFDerivAt.sub (hr.comp_hasFDerivAt x p.y.hasFDerivAt)).const_mul p.A
  have hd : HasFDerivAt (p.d s ε) (ε • (p.A • L)) x :=
    ((hw.sub_const _).const_add _).const_mul _
  have df : HasFDerivAt (p.F s ε) _ x := (hasFDerivAt_id x).add (hd.smul_const p.e)
  rw [df.fderiv, div_eq_inv_mul, mul_neg]
  rfl

lemma d_zero (x : V 4) : p.d s 0 x = 0 := zero_mul _

lemma F_zero (x : V 4) : p.F s 0 x = x := by rw [F, d_zero, zero_smul, add_zero]

lemma size_aux {s δ : ℝ} (hs : s = 1 ∨ s = -1) (hδ : |δ| < 1) (h : 0 < ε) :
    0 < s * (ε * (2 * s + δ)) ∧ ε ≤ |ε * (2 * s + δ)| ∧ |ε * (2 * s + δ)| ≤ 3 * ε := by
  have ab : 1 ≤ s * (2 * s + δ) ∧ s * (2 * s + δ) ≤ 3 := by
    obtain ⟨lo, hi⟩ := abs_lt.mp hδ
    rcases hs with rfl | rfl <;> constructor <;> linarith only [lo, hi]
  have pos : 0 < s * (ε * (2 * s + δ)) := by
    rw [mul_left_comm]
    exact mul_pos h (lt_of_lt_of_le zero_lt_one ab.1)
  have e : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨pos, ?_⟩
  rw [← one_mul |ε * _|, ← e, ← abs_mul, abs_of_pos pos, mul_left_comm]
  rw [mul_comm 3 ε]
  exact ⟨le_mul_of_one_le_right h.le ab.1, mul_le_mul_of_nonneg_left ab.2 h.le⟩

lemma size (hs : s = 1 ∨ s = -1) :
    ∀ᶠ z : V 4 × ℝ in 𝓝 (p.a, 0), 0 < z.2 →
      0 < s * p.d s z.2 z.1 ∧ z.2 ≤ |p.d s z.2 z.1| ∧ |p.d s z.2 z.1| ≤ 3 * z.2 := by
  filter_upwards [p.continuous_weight.continuousAt (Metric.ball_mem_nhds _ zero_lt_one)]
  intro z hz
  exact size_aux hs (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hz)

end Profile

/-- The added velocity in the timelike direction pays for the metric error. -/
lemma absorbs {C c d t r τ : ℝ} (hC : 0 < C) (hc : 0 < c) (h : 0 < ε)
    (lo : ε ≤ |d|) (hi : |d| ≤ 3 * ε) (hr : 0 ≤ r) (hτ : 1 ≤ τ) :
    let b := ε * (3 * C / c * (τ + r / √(|t| + ε)))
    0 < b ∧ C * |d| * (1 + r / √(|t| + |d|)) ≤ c * b := by
  have hτ' := lt_of_lt_of_le zero_lt_one hτ
  refine ⟨by positivity, ?_⟩
  calc C * |d| * (1 + r / √(|t| + |d|))
    _ ≤ C * (3 * ε) * (τ + r / √(|t| + ε)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hi hC.le) (add_le_add hτ ?_)
        (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left hr (by positivity)
        (Real.sqrt_le_sqrt (by gcongr))
    _ = _ := by field_simp

lemma time_mix {k : Cone 4} {c b : ℝ} {v e : V 4}
    (hg : k.Good) (he : k.time e) (hc : 0 < c) (hb : 0 < b)
    (herr : bil k.g v v ≤ c * b) (hcross : bil k.g e v ≤ -c) :
    k.time (v + b • e) := by
  have cross : bil k.g e (v + b • e) < 0 := by
    rw [bil_add_right, bil_smul_right]
    exact add_neg_of_nonpos_of_neg (hcross.trans (neg_nonpos.mpr hc.le))
      (mul_neg_of_pos_of_neg hb (hg.neg he))
  refine (hg.time_iff he).mpr ⟨?_, cross⟩
  rw [bil_add_left, bil_smul_left]
  refine add_neg_of_nonpos_of_neg ?_ (mul_neg_of_pos_of_neg hb cross)
  rw [bil_add_right, bil_smul_right, bil_comm hg.isSymm v e]
  exact (add_le_add herr (mul_le_mul_of_nonneg_left hcross hb.le)).trans
    (by rw [mul_neg, mul_comm c, add_neg_cancel])

lemma strict_of_unit {k k' : Cone 4} (hg : k'.Good) {L : V 4 →L[ℝ] V 4}
    (h : ∀ v, k.causal v → ‖v‖ = 1 → k'.time (L v)) :
    ∀ v, k.causal v → v ≠ 0 → k'.time (L v) := by
  intro v hv ne
  have hn := norm_pos_iff.mpr ne
  have u : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ne
  have t := hg.time_smul hn (h _ (hv.smul (inv_nonneg.mpr hn.le)) u)
  rwa [map_smul, smul_inv_smul₀ hn.ne'] at t

variable {g : Lor (flat 4)} {a e : V 4} {T : Set (V 4)}

/-- Uniform margin in the mixed contraction, by compactness on the
unit sphere. This also gives a strictly increasing linear functional. -/
lemma margin (hg : (g.cone a).Good) (he : g.time a e)
    (hc : ContinuousAt g.cone a) (hT : T ∈ 𝓝 a) :
    ∃ (τ : V 4 →L[ℝ] ℝ) (c : ℝ), ∃ B ∈ 𝓝 a, 0 < c ∧ Convex ℝ B ∧ B ⊆ T ∧
      (∀ z ∈ B, (g.cone z).Good ∧ g.time z e) ∧
      ∀ x ∈ B, ∀ z ∈ B, ∀ v, g.causal x v → ‖v‖ = 1 →
        1 ≤ τ v ∧ bil (g.mat z) e v ≤ -c := by
  have k : ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in 𝓝 (a, a), ∀ v, g.causal p.1 v → ‖v‖ = 1 →
      bil (g.mat p.2) e v ≤ -c := by
    apply exists_threshold
    let l := 𝓝 (0 : ℝ) ×ˢ 𝓝 (a, a)
    have s : Tendsto Prod.snd l (𝓝 (a, a)) := tendsto_snd
    refine Cone.eventually_forall_causal_unit (hc.tendsto.comp s.fst_nhds) ?_
    intro v hv unit
    have b : Tendsto (fun p => bil (g.mat p.1.2.2) e p.2) (l ×ˢ 𝓝 v)
        (𝓝 (bil (g.mat a) e v)) :=
      (hc.tendsto.comp (s.snd_nhds.comp tendsto_fst)).cone_g.bil tendsto_const_nhds tendsto_snd
    exact (b.eventually_lt (tendsto_fst.comp tendsto_fst).neg
      (by rw [neg_zero]; exact hg.bil_time_causal he hv (ne_zero_of_norm_one unit))).mono
      fun _ h => h.le
  obtain ⟨c, pos, k⟩ := k
  obtain ⟨S, hs, R, hr, cross⟩ := mem_nhds_prod_iff.mp k
  obtain ⟨r, rp, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hs hr)
    (inter_mem hT ((hc.tendsto.eventually_good hg).and (hc.tendsto.eventually_time_const he))))
  let f : V 4 →ₗ[ℝ] ℝ :=
    { toFun := bil (g.mat a) e
      map_add' := bil_add_right _ _
      map_smul' := bil_smul_right _ _ }
  refine ⟨c⁻¹ • (-f.toContinuousLinearMap), c, _, Metric.ball_mem_nhds a rp, pos,
    convex_ball _ _, fun _ m => (sub m).2.1, fun _ m => (sub m).2.2, ?_⟩
  intro x hx z hz v hv unit
  have d {w} (hw : w ∈ R) : bil (g.mat w) e v ≤ -c :=
    cross (show (x, w) ∈ S ×ˢ R from ⟨(sub hx).1.1, hw⟩) v hv unit
  refine ⟨?_, d (sub hz).1.2⟩
  change 1 ≤ c⁻¹ * (-bil (g.mat a) e v)
  rw [← div_eq_inv_mul, le_div_iff₀ pos, one_mul, ← neg_le_neg_iff, neg_neg]
  exact d (mem_of_mem_nhds hr)

/-- Conditions at one point of a shifting map. -/
structure Works (g : Lor (flat 4)) (T : Set (V 4))
    (s : ℝ) (F : V 4 → V 4) (x : V 4) : Prop where
  maps : F x ∈ T
  strict : ∀ v, g.causal x v → v ≠ 0 → g.time (F x) (fderiv ℝ F x v)
  along : segment ℝ x (F x) ⊆ T
  time : ∀ z ∈ segment ℝ x (F x), g.time z (s • (F x - x))

lemma find_profile (h : DirectionAt g a) (hg : (g.cone a).Good)
    (hc : ContinuousAt g.cone a) (hT : T ∈ 𝓝 a) :
    ∃ p : Profile, ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∀ᶠ z : V 4 × ℝ in 𝓝 (a, 0), 0 < z.2 → Works g T s (p.F s z.2) z.1 := by
  obtain ⟨e, y, C, he, hC, hyp⟩ := h
  obtain ⟨τ, c, B, ba, cp, cv, sub, good, cross⟩ := margin hg he hc hT
  let p : Profile := ⟨a, e, τ, y, 3 * C / c⟩
  refine ⟨p, fun s hs => ?_⟩
  have td : Tendsto (fun z : V 4 × ℝ => p.d s z.2 z.1) (𝓝 (a, 0)) (𝓝 0) :=
    by simpa only [ContinuousAt, Profile.d_zero] using
      (p.continuous_d s).continuousAt (x := (a, 0))
  have tf : Tendsto (fun z : V 4 × ℝ => p.F s z.2 z.1) (𝓝 (a, 0)) (𝓝 a) :=
    by simpa only [ContinuousAt, Profile.F_zero] using
      (p.continuous_F s).continuousAt (x := (a, 0))
  filter_upwards [continuousAt_fst ba, tf ba, p.size s hs,
    (continuousAt_fst.prodMk_nhds td).eventually hyp]
  rintro ⟨x, ε⟩ hx hf hd hv hε
  change x ∈ B at hx
  change p.F s ε x ∈ B at hf
  obtain ⟨dp, lo, hi⟩ := hd hε
  refine ⟨sub hf, strict_of_unit (good _ hf).1 ?_, (cv.segment_subset hx hf).trans sub, ?_⟩
  · intro v kv uv
    obtain ⟨yv, err⟩ := hv v kv uv
    obtain ⟨tau, neg⟩ := cross x hx _ hf v kv uv
    obtain ⟨bp, b⟩ := absorbs (t := y x) hC cp hε lo hi (neg_nonneg.mpr yv) tau
    rw [p.deriv_F s hε]
    exact time_mix (good _ hf).1 (good _ hf).2 cp bp (err.trans b) neg
  · intro z hz
    obtain ⟨gz, tz⟩ := good z (cv.segment_subset hx hf hz)
    rw [Profile.F, add_sub_cancel_left, smul_smul]
    exact gz.time_smul dp tz

/-- Shift lemma: on a fixed neighborhood, one can take strictly deforming
maps close to identity at a given point, with timelike displacement of the
chosen sign. -/
theorem shift (h : DirectionAt g a) (hg : (g.cone a).Good)
    (hc : ContinuousAt g.cone a) (hT : T ∈ 𝓝 a) :
    ∃ S, IsOpen S ∧ a ∈ S ∧ S ⊆ T ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x, ∀ U ∈ 𝓝 x,
        ∃ F, ContDiff ℝ 1 F ∧ F x ∈ U ∧ ∀ y ∈ S, Works g T s F y := by
  obtain ⟨p, hp⟩ := find_profile h hg hc hT
  obtain ⟨S, hS, J, hJ, sub⟩ :=
    mem_nhds_prod_iff.mp ((hp 1 (.inl rfl)).and (hp (-1) (.inr rfl)))
  refine ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.mpr (inter_mem hS hT),
    interior_subset.trans inter_subset_right, fun s hs x U hU => ?_⟩
  have tf : Tendsto (fun ε => p.F s ε x) (𝓝 0) (𝓝 x) := by
    have := ((p.continuous_F s).comp
      ((continuous_const (y := x)).prodMk continuous_id)).continuousAt (x := 0)
    simpa only [ContinuousAt, Function.comp_def, id_eq, Profile.F_zero] using this
  obtain ⟨ε, hε, jε, fε⟩ :=
    Filter.nonempty_of_mem (inter_mem_nhdsWithin (Ioi 0) (inter_mem hJ (tf hU)))
  refine ⟨_, p.cd_F s hε, fε, fun y hy => ?_⟩
  have hpair : (y, ε) ∈ S ×ˢ J := ⟨(interior_subset hy).1, jε⟩
  rcases hs with rfl | rfl
  · exact (sub hpair).1 hε
  · exact (sub hpair).2 hε

end Shift

namespace DirectionAt

variable {g : Lor (flat 4)} {a : V 4}

public lemma bil_le_four (A : Mat 4 4) (v w : V 4) :
    bil A v w ≤ 16 * ‖A‖ * ‖v‖ * ‖w‖ := by
  have b := (le_abs_self _).trans (abs_bil_le A v w)
  rw [show ((4 : ℕ):ℝ) ^ 2 = 16 by norm_num] at b
  exact b

lemma metric_bound (A B : Mat 4 4) (v : V 4) (hn : bil A v v ≤ 0)
    (unit : ‖v‖ = 1) : bil B v v ≤ 16 * ‖B - A‖ := by
  have h := bil_le_four (B - A) v v
  rw [sub_bil, unit, mul_one, mul_one] at h
  linarith only [h, hn]

public lemma of_lipschitz (hg : (g.cone a).Good) {s : Set (V 4)} {K : NNReal}
    (hs : s ∈ 𝓝 a) (h : LipschitzOnWith K (fun x : V 4 => g.mat x) s) : DirectionAt g a := by
  obtain ⟨e, he⟩ := hg.exists_time
  refine ⟨e, 0, 16 * K * ‖e‖ + 1, he, by positivity, ?_⟩
  have t : Tendsto (fun p : V 4 × ℝ => p.1 + p.2 • e) (𝓝 (a, 0)) (𝓝 a) := by
    have : Continuous (fun p : V 4 × ℝ => p.1 + p.2 • e) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    simpa only [zero_smul, add_zero] using this.tendsto (a, 0)
  filter_upwards [continuousAt_fst hs, t hs]
  rintro ⟨x, d⟩ hx hz v hv unit
  simp only [zero_apply, neg_zero, zero_div, add_zero, mul_one]
  have b := h.dist_le_mul (x + d • e) hz x hx
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at b
  refine ⟨le_rfl, (metric_bound _ _ _ hv.1 unit).trans ?_⟩
  linarith only [b, abs_nonneg d]

public lemma of_contDiff (hg : (g.cone a).Good)
    (h : ContDiffAt ℝ 1 (fun x : V 4 => g.mat x) a) : DirectionAt g a := by
  obtain ⟨_, _, hs, k⟩ := h.exists_lipschitzOnWith
  exact of_lipschitz hg hs k

end DirectionAt

end

/-!
## Push-up from local directional control

We use a transitive relation: from near the start one can get to the
end by a timelike trip; similarly from the start one can get to points
near the end. Chronological openness then implies inclusion of
chronological pasts, reverse inclusion of chronological futures. For
push-up it suffices to check this relation contains the causal relation
locally.

For a causal pair in a chart, use the local deformation of the shift lemma
in the past or future direction. Both endpoints are shifted. The
deformed endpoints are chronologically related (for distinct original
endpoints), and we control the short timelike chords back to
the original points.
-/

section

attribute [local irreducible] CdWithinAt HasJacWithinAt

open Filter Set
open scoped Topology

variable {M : Mfd 4} {g : Lor M} {U S : Set M} {x y z : M}

/-- Can approximate on either side by strict chronology. -/
structure Approx (g : Lor M) (U : Set M) (x y : M) : Prop where
  past : ∃ᶠ p in 𝓝 x, g.Chron U p y
  future : ∃ᶠ p in 𝓝 y, g.Chron U x p

lemma Approx.map {N : Mfd 4} {k : Lor N} {T : Set N} {f : M → N}
    (h : g.Approx U x y) (hx : ContinuousAt f x) (hy : ContinuousAt f y)
    (m : ∀ a b, g.Chron U a b → k.Chron T (f a) (f b)) :
    k.Approx T (f x) (f y) :=
  ⟨hx.tendsto.frequently (h.past.mono fun _ => m _ _),
   hy.tendsto.frequently (h.future.mono fun _ => m _ _)⟩

variable [PathTheory]

lemma Approx.left (h : g.Approx U x y) (hg : g.GoodOn U) (o : IsOpen U)
    (hz : g.Chron U z x) : g.Chron U z y := by
  obtain ⟨p, a, b⟩ := (h.past.and_eventually (hz.eventually_right hg o)).exists
  exact b.trans a

lemma Approx.right (h : g.Approx U x y) (hg : g.GoodOn U) (o : IsOpen U)
    (hz : g.Chron U y z) : g.Chron U x z := by
  obtain ⟨p, a, b⟩ := (h.future.and_eventually (hz.eventually_left hg o)).exists
  exact a.trans b

lemma approx_trans (hg : g.GoodOn U) (o : IsOpen U)
    (h : g.Approx U x y) (k : g.Approx U y z) : g.Approx U x z :=
  ⟨h.past.mono (fun _ => k.left hg o), k.future.mono (fun _ => h.right hg o)⟩

lemma push_of_local (hg : g.GoodOn U) (o : IsOpen U)
    (k : ∀ a ∈ U, ∃ S ∈ 𝓝 a, ∀ x y, g.Causal S x y → g.Approx U x y) :
    g.PushUp U := by
  have h {x y} (h : g.Causal U x y) : g.Approx U x y := by
    refine h.of_local _ (approx_trans hg o) ?_
    intro a ha
    obtain ⟨S, n, r⟩ := k _ ha
    exact ⟨S, n, fun _ _ p => r _ _ (p.mono inter_subset_right)⟩
  exact ⟨fun p q => (h q).left hg o p, fun p q => (h p).right hg o q⟩

lemma approx_refl (hg : g.GoodOn U) (o : IsOpen U) (hx : x ∈ U) :
    g.Approx U x x :=
  let b := hg.frequent_chron (o.mem_nhds hx)
  ⟨b.2, b.1⟩

lemma locally_push (hg : g.GoodOn U) (h : ∀ x ∈ U, ∃ S ∈ 𝓝 x, g.PushOn S) :
    g.PushOn U := by
  intro T o sub
  refine push_of_local (hg.mono sub) o ?_
  intro a ha
  obtain ⟨S, hs, ps⟩ := h a (sub ha)
  obtain ⟨W, s, w, m⟩ := mem_nhds_iff.mp (inter_mem hs (o.mem_nhds ha))
  refine ⟨W, w.mem_nhds m, fun x y hxy => ?_⟩
  have p := ps W w (s.trans inter_subset_left)
  have i := s.trans inter_subset_right
  have gw := hg.mono (i.trans sub)
  constructor
  · exact (approx_refl gw w hxy.left_mem).past.mono fun _ b => (p.left b hxy).mono i
  · exact (approx_refl gw w hxy.right_mem).future.mono fun _ b => (p.right hxy b).mono i

section Flat

open Shift
variable {k : Lor (flat 4)} {T W : Set (V 4)} {a : V 4}

lemma chronological_shift (hg : k.GoodOn T) (o : IsOpen T) (sub : W ⊆ T)
    {x y : V 4} (h : k.Causal W x y) (ne : x ≠ y)
    {s : ℝ} {F : V 4 → V 4} (hc : ContDiff ℝ 1 F) (w : ∀ z ∈ W, Works k T s F z) :
    k.Chron T (F x) (F y) := by
  refine h.map_strict ne (hg.mono sub) hg o (fun _ hz => (w _ hz).maps)
    (fun _ _ => cdAt_flat_iff.mpr hc.contDiffAt) ?_
  intro z hz v
  rw [jac_flat_mulVec]
  exact (w z hz).strict v

lemma local_flat (h : k.DirectionAt a) (hg : k.GoodOn T) (o : IsOpen T)
    (ha : a ∈ T) (hc : ContinuousAt k.cone a) :
    ∃ W ∈ 𝓝 a, W ⊆ T ∧ ∀ x y, k.Causal W x y → k.Approx T x y := by
  obtain ⟨W, ow, aw, sub, f⟩ := shift h (hg.good _ ha) hc (o.mem_nhds ha)
  refine ⟨W, ow.mem_nhds aw, sub, fun x y hxy => ?_⟩
  by_cases ne : x = y
  · subst y
    exact approx_refl hg o (sub hxy.left_mem)
  constructor
  · refine frequently_iff.mpr fun {U} n => ?_
    obtain ⟨F, cd, near, works⟩ := f (-1) (.inr rfl) x U n
    refine ⟨_, near, (chronological_shift hg o sub hxy ne cd works).trans ?_⟩
    have w := works y hxy.right_mem
    refine Chron.of_segment ?_ ?_
    · rw [segment_symm]; exact w.along
    · rw [segment_symm]
      simpa only [neg_one_smul, neg_sub] using w.time
  · refine frequently_iff.mpr fun {U} n => ?_
    obtain ⟨F, cd, near, works⟩ := f 1 (.inl rfl) y U n
    refine ⟨_, near, Chron.trans ?_ (chronological_shift hg o sub hxy ne cd works)⟩
    have w := works x hxy.left_mem
    exact Chron.of_segment w.along (by simpa only [one_smul] using w.time)

end Flat

lemma local_chart (hg : g.GoodOn U) (o : IsOpen U)
    {c : OpenPartialHomeomorph M (V 4)} (hc : IsChart M 1 c)
    {a : M} (ha : a ∈ U) (ac : a ∈ c.source)
    (h : ((g.inChart c).cone (c a)).Good → (g.inChart c).DirectionAt (c a)) :
    ∃ S ∈ 𝓝 a, ∀ x y, g.Causal S x y → g.Approx U x y := by
  let T := c.target ∩ c.symm ⁻¹' U
  have ot : IsOpen T := c.symm.isOpen_inter_preimage o
  have mem : c a ∈ T := ⟨c.map_source ac, show c.symm (c a) ∈ U by rwa [c.left_inv ac]⟩
  have gt : (g.inChart c).GoodOn T := hg.inChart hc inter_subset_left (fun _ hz => hz.2)
  have ct : ContinuousAt (g.inChart c).cone (c a) :=
    (goodOn_flat.mp gt).2.continuousAt (ot.mem_nhds mem)
  obtain ⟨W, n, _, k⟩ := local_flat (h (gt.good _ mem)) gt ot mem ct
  refine ⟨_, inter_mem (c.open_source.mem_nhds ac) (c.continuousAt ac n), fun x y hxy => ?_⟩
  have hx := hxy.left_mem.1
  have hy := hxy.right_mem.1
  have p : (g.inChart c).Causal W (c x) (c y) :=
    hxy.inChart hc inter_subset_left (fun _ hz => hz.2)
  rw [← c.left_inv hx, ← c.left_inv hy]
  refine (k _ _ p).map (c.symm.continuousAt (c.map_source hx))
    (c.symm.continuousAt (c.map_source hy)) ?_
  exact fun _ _ t => t.of_inChart hc inter_subset_left (fun _ hz => hz.2)

/-- To check push-up it suffices to satisfy the directional modulus
condition in some chart at each point. -/
public theorem PushOn.of_direction (hg : g.GoodOn U)
    (h : ∀ a ∈ U, ∃ c, IsChart M 1 c ∧ a ∈ c.source ∧
      (((g.inChart c).cone (c a)).Good → (g.inChart c).DirectionAt (c a))) :
    g.PushOn U := by
  intro V o s
  refine push_of_local (hg.mono s) o ?_
  intro a ha
  obtain ⟨c, hc, ac, k⟩ := h a (s ha)
  exact local_chart (hg.mono s) o hc ha ac k

lemma regular_push (reg : g.Regular 1 U) : g.PushOn U := by
  refine .of_direction reg.toGoodOn fun a ha => ?_
  exact ⟨M.chart a, M.isChart a, M.mem a, fun good =>
    DirectionAt.of_contDiff good (reg.smooth _ ha a (M.mem a))⟩

public theorem makePushAPI : PushAPI where
  pushOn := regular_push
  of_locally := locally_push

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.makePushAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
