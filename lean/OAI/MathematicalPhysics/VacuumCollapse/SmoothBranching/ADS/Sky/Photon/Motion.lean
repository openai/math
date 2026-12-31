module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon.Stable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon.Whirls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# A finite ray, with the clock as parameter

Pointwise affine-geodesic equation, chart and momentum identities; cutting to
a late tail and reparameterizing there by Boyer–Lindquist time.
Also coherent choice of longitude on a compact window, and choice of windows
from the optical hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open Coord _root_.Filter _root_.Set
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-- Pointwise affine-geodesic equation, allowing any parameterization
with `dλ/dt = a` (`λ` denotes affine parameter). `v` is the
velocity with respect to `λ`. -/
@[mk_iff]
structure Motion (g : Field4) (μ : ℝ) (x v : ℝ → V 4) (a t : ℝ) : Prop where
  dx : HasDerivAt x (a • v t) t
  dv : HasDerivAt v (-(a • christApply g (x t) (v t) (v t))) t
  mass : bil (g (x t)) (v t) (v t) = -μ
  ne : v t ≠ 0

variable {g g' : Field4} {μ a t : ℝ} {x v : ℝ → V 4}

/-- Lower indices along the curve; take spatial components for momentum. -/
def lower (g : Field4) (x v : ℝ → V 4) (t : ℝ) : V 4 := g (x t) *ᵥ v t

def momentum (g : Field4) (x v : ℝ → V 4) (t : ℝ) : V 3 := sp (lower g x v t)

/-- Forcing covector in Euler–Lagrange form. -/
def force (g : Field4) (x v : V 4) : V 4 := fun i =>
  2⁻¹ * bil (fderiv ℝ g x (Pi.single i 1)) v v

namespace Motion

theorem congr (h : Motion g μ x v a t) {y w} (hy : y =ᶠ[𝓝 t] x)
    (hw : w =ᶠ[𝓝 t] v) : Motion g μ y w a t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hw.self_of_nhds]
  · exact h.dx.congr_of_eventuallyEq hy
  · rw [hy.self_of_nhds]
    exact h.dv.congr_of_eventuallyEq hw
  · rw [hy.self_of_nhds]
    exact h.mass
  · exact h.ne

theorem change_g (h : Motion g μ x v a t) (he : g' =ᶠ[𝓝 (x t)] g) :
    Motion g' μ x v a t :=
  ⟨h.dx, by rw [christApply_congr he]; exact h.dv, by rw [he.self_of_nhds]; exact h.mass, h.ne⟩

theorem scale (h : Motion g μ x v a t) {c : ℝ} (hc : c ≠ 0) :
    Motion (c • g) (c * μ) x v a t :=
  ⟨h.dx, by rw [christApply_smul hc]; exact h.dv, by
    rw [Pi.smul_apply, smul_bil, h.mass, mul_neg], h.ne⟩

variable [CurvatureAPI]

omit [CurvatureAPI] in
theorem d_mulVec {M : ℝ → Mat 4 4} {M' : Mat 4 4} {v' : V 4}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun t => M t *ᵥ v t) (M' *ᵥ v t + M t *ᵥ v') t :=
  (mulVecB.hasFDerivAt.comp_hasDerivAt t hM).clm_apply hv

theorem d_lower (h : Motion g μ x v a t) (hg : IsMetricAt 1 g (x t)) :
    HasDerivAt (lower g x v) (a • force g (x t) (v t)) t := by
  have hM := (hg.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h.dx
  convert d_mulVec hM h.dv using 1
  · rfl
  rw [map_smul, Matrix.smul_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul]
  ext i
  dsimp [force]
  rw [← bil_single_left, ← bil_single_left, hg.bil_christApply]
  ring

theorem d_momentum (h : Motion g μ x v a t) (hg : IsMetricAt 1 g (x t)) :
    HasDerivAt (momentum g x v) (a • sp (force g (x t) (v t))) t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp (h.d_lower hg) i.succ

omit [CurvatureAPI] in
private theorem hd_iff {w w' : ℝ → V 4} {dw dw' : V 4} {F : V 4 → V 4}
    (hw : DifferentiableAt ℝ w t) (hmap : ∀ {d}, HasDerivAt w d t → HasDerivAt w' (F d) t)
    (he : F dw = dw') (hinj : Function.Injective F) :
    HasDerivAt w dw t ↔ HasDerivAt w' dw' t := by
  subst dw'
  refine ⟨hmap, fun hw' => ?_⟩
  rw [← hinj ((hmap hw.hasDerivAt).unique hw')]
  exact hw.hasDerivAt

theorem push_iff {F : V 4 → V 4} (hg : IsMetricAt 1 g (F (x t)))
    (hf : ContDiffAt ℝ 2 F (x t)) (hn : (jacmat F (x t)).det ≠ 0)
    (hxd : DifferentiableAt ℝ x t) (hvd : DifferentiableAt ℝ v t) :
    Motion (pullback F g) μ x v a t ↔
      Motion g μ (F ∘ x) (fun t => jacmat F (x t) *ᵥ v t) a t := by
  have hinj := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  have hj := (hf.jacmat (r := 1) (by decide)).differentiableAt one_ne_zero
  rw [motion_iff, motion_iff]
  simp only [Function.comp_apply, bil_pullback]
  have hx : HasDerivAt x (a • v t) t ↔
      HasDerivAt (F ∘ x) (a • (jacmat F (x t) *ᵥ v t)) t :=
    hd_iff hxd
      (fun hx => by rw [jacmat_mulVec]
                    exact (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hx)
      (Matrix.mulVec_smul ..) hinj
  rw [← hx]
  refine and_congr_right fun dx => and_congr ?_ (and_congr_right fun _ => not_congr ?_)
  · refine hd_iff hvd
      (d_mulVec (hj.hasFDerivAt.comp_hasDerivAt t dx)) ?_ (fun i j e => hinj (add_left_cancel e))
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, hg.christApply_pullback hf hn,
      map_smul, Matrix.smul_mulVec, smul_add]
    abel
  · simpa only [Matrix.mulVec_zero] using (hinj.eq_iff (a := v t) (b := 0)).symm

end Motion

/-- Criterion transfers by a chart and a constant unit conversion. -/
theorem NoCapture.transfer [CurvatureAPI] {Ω Ω' : Set (V 4)} {T T' : V 4 → ℝ}
    (h : NoCapture g Ω T) (hg : ∀ z ∈ Ω, IsMetricAt 1 g z)
    (F : V 4 → V 4) {c : ℝ} (hc : 0 < c)
    (hF : ∀ z ∈ Ω', F z ∈ Ω ∧ ContDiffAt ℝ 2 F z ∧ (jacmat F z).det ≠ 0 ∧
      c • g' =ᶠ[𝓝 z] pullback F g)
    (ht : ∀ D : ℝ, ∃ C : ℝ, ∀ z ∈ Ω', C ≤ T' z → D ≤ T (F z)) :
    NoCapture g' Ω' T' := by
  intro a b hab x v μ hμ hr hlim
  refine h a b hab (F ∘ x) (fun t => jacmat F (x t) *ᵥ v t) (c * μ) (by positivity) ?_ ?_
  · intro t hm
    obtain ⟨hz, hv, hmass, dx, dv⟩ := hr t hm
    have h' : Motion g' μ x v 1 t :=
      ⟨by rwa [one_smul], by rwa [one_smul], hmass, hv⟩
    obtain ⟨hz', hf, hn, he⟩ := hF _ hz
    have m := (Motion.push_iff (hg _ hz') hf hn dx.differentiableAt dv.differentiableAt).mp
      ((h'.scale hc.ne').change_g he.symm)
    rw [motion_iff, one_smul, one_smul] at m
    exact ⟨hz', m.2.2.2, m.2.2.1, m.1, m.2.1⟩
  · apply tendsto_atTop.2
    intro D
    obtain ⟨C, hC⟩ := ht D
    filter_upwards [hlim.eventually (eventually_ge_atTop C), Ioo_mem_nhdsLT hab] with t ht' hm
    exact hC _ (hr t hm).1 ht'

/-! ### Time speed -/

/-- A crude world estimate, used only to reparameterize a capture. -/
structure ClockOK (g : Field4) (Ω : Set (V 4)) : Prop where
  ne {z v} : z ∈ Ω → v ≠ 0 → bil (g z) v v ≤ 0 → v 0 ≠ 0
  bound : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Ω, ∀ v, bil (g z) v v ≤ 0 →
    -christApply g z v v 0 ≤ C * v 0 ^ 2

/-- Positive derivative blowing up at a finite endpoint. -/
private theorem speed {α β C : ℝ} (hab : α < β) (hC : 0 < C) {t u : ℝ → ℝ}
    (hd : ∀ s ∈ Ioo α β, HasDerivAt t (u s) s)
    (hd' : ∀ s ∈ Ioo α β, u s ≠ 0 ∧ ∃ u', HasDerivAt u u' s ∧ u' ≤ C * u s ^ 2)
    (ht : Tendsto t (𝓝[<] β) atTop) :
    Tendsto u (𝓝[<] β) atTop := by
  have hu : ContinuousOn u (Ioo α β) := fun s hs =>
    let ⟨_, d, _⟩ := (hd' s hs).2
    d.continuousAt.continuousWithinAt
  have hm : MonotoneOn (fun s => (u s)⁻¹ + C * s) (Ioo α β) := by
    have aux (s) (hs : s ∈ Ioo α β) :
        ∃ d, HasDerivAt (fun s => (u s)⁻¹ + C * s) d s ∧ 0 ≤ d := by
      obtain ⟨h, d, h1, h2⟩ := hd' s hs
      refine ⟨_, (h1.inv h).add ((hasDerivAt_id' s).const_mul C), ?_⟩
      field_simp
      exact div_nonneg (by linarith only [h2]) (sq_nonneg _)
    refine monotoneOn_of_deriv_nonneg (convex_Ioo ..) (fun s hs => ?_) (fun s hs => ?_)
      (fun s hs => ?_)
    · exact (aux s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact (aux s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · obtain ⟨_, hd, he⟩ := aux s (interior_subset hs)
      rwa [hd.deriv]
  refine tendsto_atTop.2 fun D => ?_
  obtain ⟨B, hD, hB⟩ : ∃ B, D ≤ B ∧ 0 < B := ⟨_, le_max_left D 1, by positivity⟩
  have hs : ∀ᶠ s in 𝓝[<] β, C * (β - s) < (2 * B)⁻¹ :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using (show 0 < (2 * B)⁻¹ by positivity)))
  filter_upwards [Ioo_mem_nhdsLT hab, hs] with s hs hsmall
  obtain ⟨y, hy, hy'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hs.2)).and
    (ht.eventually (eventually_ge_atTop (t s + 2 * B * (β - s))))).exists
  have hsub : Icc s y ⊆ Ioo α β := fun _ hz =>
    ⟨hs.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope t u hy.1
    (fun _ hw => (hd _ (hsub hw)).continuousAt.continuousWithinAt)
    (fun _ hw => hd _ (hsub (Ioo_subset_Icc_self hw)))
  have hzm := hsub (Ioo_subset_Icc_self hz)
  have hz' : 2 * B ≤ u z := by
    rw [he, le_div_iff₀ (sub_pos.mpr hy.1)]
    nlinarith only [hy', mul_lt_mul_of_pos_left hy.2 hB]
  have hpos : 0 < u s := by
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := isPreconnected_Ioo.intermediate_value hs hzm hu
      (show 0 ∈ Icc _ _ from ⟨h, hz'.trans' (by positivity)⟩)
    exact (hd' w hw).1 hw'
  refine hD.trans ((inv_le_inv₀ hpos hB).mp ?_)
  rw [show B⁻¹ = (2 * B)⁻¹ + (2 * B)⁻¹ by field_simp; norm_num]
  linarith only [hm hs hzm hz.1.le, mul_lt_mul_of_pos_left hzm.2 hC,
    inv_anti₀ (by positivity) hz', hsmall]

private theorem invert {α β : ℝ} (hab : α < β) {t u : ℝ → ℝ}
    (hd : ∀ s ∈ Ioo α β, HasDerivAt t (u s) s)
    (hu : ∀ s ∈ Ioo α β, 0 < u s) (ht : Tendsto t (𝓝[<] β) atTop) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ l : ℝ → ℝ, ∀ r, t₀ ≤ r →
      l r ∈ Ioo α β ∧ t (l r) = r ∧ HasDerivAt l (u (l r))⁻¹ r := by
  have hc := HasDerivAt.continuousOn hd
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo ..) hc
    (fun _ hs => (hd _ (interior_subset hs)).hasDerivWithinAt)
    (fun _ hs => hu _ (interior_subset hs))
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hab
  have hex (r) (hr : t s < r) : r ∈ t '' Ioo α β := by
    obtain ⟨z, hz, hz'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hab)).and
      (ht.eventually (eventually_ge_atTop r))).exists
    exact isPreconnected_Ioo.intermediate_value hs hz hc ⟨hr.le, hz'⟩
  choose! l hl he using hex
  obtain ⟨b, hb⟩ := exists_gt (max 0 (t s))
  obtain ⟨hb, hb'⟩ := max_lt_iff.mp hb
  refine ⟨b, hb, l, fun r hr => ?_⟩
  have hr' := hb'.trans_le hr
  have hz := hl r hr'
  refine ⟨hz, he _ hr', HasDerivAt.of_local_left_inverse ?_ (hd _ hz) (hu _ hz).ne'
    (eventually_gt_nhds hr' |>.mono (fun _ h => he _ h))⟩
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := exists_between (max_lt hz.1 hx)
    have hmy : y ∈ Ioo α β := ⟨(max_lt_iff.mp hy).1, hy'.trans hz.2⟩
    have h := hm hmy hz hy'
    rw [he _ hr'] at h
    filter_upwards [lt_mem_nhds hr', lt_mem_nhds h] with z h1 h2
    exact (max_lt_iff.mp hy).2.trans ((hm.lt_iff_lt hmy (hl _ h1)).mp (by rwa [he _ h1]))
  · obtain ⟨y, hy', hy⟩ := exists_between (lt_min hz.2 hx)
    have hmy : y ∈ Ioo α β := ⟨hz.1.trans hy', (lt_min_iff.mp hy).1⟩
    have h := hm hz hmy hy'
    rw [he _ hr'] at h
    filter_upwards [lt_mem_nhds hr', gt_mem_nhds h] with z h1 h2
    exact (show _ < y from (hm.lt_iff_lt (hl _ h1) hmy).mp (by rwa [he _ h1])).trans
      (lt_min_iff.mp hy).2

/-- Final part of a putative capture, parameterized by coordinate time.
Affine length now ≤ 1. -/
structure FastTail (g : Field4) (Ω : Set (V 4)) (μ b t₀ : ℝ)
    (x v : ℝ → V 4) (l : ℝ → ℝ) : Prop where
  start : 0 < t₀
  runs {t : ℝ} : t₀ ≤ t → Motion g μ x v (v t 0)⁻¹ t
  mem {t : ℝ} : t₀ ≤ t → x t ∈ Ω
  clock {t : ℝ} : t₀ ≤ t → x t 0 = t
  fast {t : ℝ} : t₀ ≤ t → b ≤ v t 0
  affine {t : ℝ} : t₀ ≤ t → HasDerivAt l (v t 0)⁻¹ t
  length {t : ℝ} : t₀ ≤ t → l t ∈ Ioo (0:ℝ) 1

theorem ClockOK.fast {Ω : Set (V 4)} (h : ClockOK g Ω)
    (hc : ¬ NoCapture g Ω (fun z => z 0)) :
    ∃ μ, 0 ≤ μ ∧ ∀ b, 0 < b → ∃ t₀ x v l, FastTail g Ω μ b t₀ x v l := by
  unfold NoCapture at hc
  push Not at hc
  obtain ⟨α, β, hab, x, v, μ, hμ, hrun, hlim⟩ := hc
  have dt (s) (hs : s ∈ Ioo α β) : HasDerivAt (fun s => x s 0) (v s 0) s :=
    hasDerivAt_pi.mp (hrun s hs).2.2.2.1 0
  obtain ⟨C, hC, hbd⟩ := h.bound
  have hs : Tendsto (fun s => v s 0) (𝓝[<] β) atTop := by
    refine speed hab hC dt ?_ hlim
    intro s hs
    obtain ⟨hm, hn, he, _, hd⟩ := hrun s hs
    have hmass := he.trans_le (neg_nonpos.mpr hμ)
    exact ⟨h.ne hm hn hmass, _, hasDerivAt_pi.mp hd 0, hbd _ hm _ hmass⟩
  refine ⟨μ, hμ, fun b hb => ?_⟩
  have hev : ∀ᶠ s in 𝓝[<] β, s ∈ Ioo α β ∧ b ≤ v s 0 ∧ β - 1 < s := by
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsLT hab)).and ((hs.eventually
      (eventually_ge_atTop b)).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (by linarith))))
  obtain ⟨γ, hγ, hlate⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  obtain ⟨t₀, h₀, l, hl⟩ := invert hγ (fun s hs => dt _ (hlate hs).1)
    (fun _ hs => hb.trans_le (hlate hs).2.1) hlim
  have q {t : ℝ} (ht : t₀ ≤ t) := hlate (hl t ht).1
  refine ⟨t₀, x ∘ l, v ∘ l, fun t => l t - (β - 1),
    ⟨h₀, ?_, fun ht => (hrun _ (q ht).1).1, fun ht => (hl _ ht).2.1,
      fun ht => (q ht).2.1, fun ht => (hl _ ht).2.2.sub_const _, ?_⟩⟩
  · intro t ht
    obtain ⟨_, hn, he, dx, dv⟩ := hrun _ (q ht).1
    have dl := (hl _ ht).2.2
    exact ⟨dx.scomp _ dl, by rw [← smul_neg]; exact dv.scomp _ dl, he, hn⟩
  · intro t ht
    exact ⟨sub_pos.mpr (q ht).2.2, by linarith only [(q ht).1.2]⟩

/-! ### Longitude

Lift to polar coordinates locally wherever cylindrical radius is at least
0.1. We need a coherent lift on a compact time interval. A short
continuation argument suffices.
-/

open Ax hiding polar
open scoped Real

def polVel (y v : ℝ → V 4) (t : ℝ) : V 4 := (polarJac (y t))⁻¹ *ᵥ v t

structure LiftAt (x y : ℝ → V 4) (t : ℝ) : Prop where
  diff : DifferentiableAt ℝ y t
  mem : y t ∈ polarDom
  lift : Ax.polar ∘ y =ᶠ[𝓝 t] x

theorem polar_eq_pullback (g : Field4) : polar g = pullback Ax.polar g := by
  funext z
  unfold polar pullback
  rw [jacmat_polar]

namespace LiftAt
variable {y y' : ℝ → V 4}

theorem eq (h : LiftAt x y t) : Ax.polar (y t) = x t := h.lift.self_of_nhds

theorem metric (h : LiftAt x y t) (hg : IsMetricAt 1 g (x t)) :
    IsMetricAt 1 (polar g) (y t) := by
  rw [← h.eq] at hg
  rw [polar_eq_pullback]
  exact hg.pullback contDiff_polar.contDiffAt (det_polar_ne h.mem)

theorem vel_eq_aux (v : ℝ → V 4) (hm : y t ∈ polarDom) :
    jacmat Ax.polar (y t) *ᵥ polVel y v t = v t := by
  rw [polVel, ← jacmat_polar, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (det_polar_ne hm)), Matrix.one_mulVec]

theorem vel_eq (h : LiftAt x y t) (v : ℝ → V 4) :
    polarJac (y t) *ᵥ polVel y v t = v t := by
  rw [← jacmat_polar, vel_eq_aux _ h.mem]

theorem motion [CurvatureAPI] (h : LiftAt x y t) (hg : IsMetricAt 1 g (x t))
    (hc : Motion g μ x v a t) : Motion (polar g) μ y (polVel y v) a t := by
  rw [polar_eq_pullback]
  rw [← h.eq] at hg
  have hf := (contDiff_polar (k := 2)).contDiffAt (x := y t)
  have hn := det_polar_ne h.mem
  have hd : DifferentiableAt ℝ (polVel y v) t := by
    unfold polVel
    simp only [← jacmat_polar]
    have dj := (hf.jacmat (r := 1) (by decide)).differentiableAt one_ne_zero
    exact ((dj.comp t h.diff).matrix_inv hn).matrix_mulVec hc.dv.differentiableAt
  apply (Motion.push_iff hg hf hn h.diff hd).mpr
  apply hc.congr h.lift
  filter_upwards [h.diff.continuousAt (isOpen_polarDom.mem_nhds h.mem)]
    with s hs using vel_eq_aux v hs

theorem lower_eq (h : LiftAt x y t) (g : Field4) (v : ℝ → V 4) :
    lower (polar g) y (polVel y v) t =
    (polarJac (y t))ᵀ *ᵥ lower g x v t := by
  rw [lower, polar, h.eq, pull, ← Matrix.mulVec_mulVec, h.vel_eq,
    ← Matrix.mulVec_mulVec, lower]

theorem congr (h : LiftAt x y t) (he : y' =ᶠ[𝓝 t] y) : LiftAt x y' t :=
  ⟨h.diff.congr_of_eventuallyEq he, by rw [he.self_of_nhds]; exact h.mem,
    (he.fun_comp Ax.polar).trans h.lift⟩

theorem local_eq (h : LiftAt x y t) (h' : LiftAt x y' t) (he : y t = y' t) :
    y =ᶠ[𝓝 t] y' := by
  have hm : y t ∈ polarPatch (y t 1) :=
    ⟨h.mem, by rw [sub_self, abs_zero]; positivity⟩
  have hm' : y' t ∈ polarPatch (y t 1) := by rwa [← he]
  filter_upwards [h.diff.continuousAt.eventually
      (eventually_mem_set.mpr (isOpen_polarPatch.mem_nhds hm)),
    h'.diff.continuousAt.eventually
      (eventually_mem_set.mpr (isOpen_polarPatch.mem_nhds hm')),
    h.lift.trans h'.lift.symm] with s hs hs' e
  rw [← polarInv_polar hs, ← polarInv_polar hs']
  exact congrArg _ e

theorem shift (h : LiftAt x y t) (k : ℤ) :
    LiftAt x (shiftZ (k * (2 * π)) ∘ y) t := by
  refine ⟨((contDiff_shiftZ _).differentiable one_ne_zero _).comp t h.diff,
    (polarDom_shiftZ _).mpr h.mem, ?_⟩
  filter_upwards [h.lift] with s hs
  rw [Function.comp_apply, Function.comp_apply, polar_shiftZ_period]
  exact hs

end LiftAt

private def Patch (x : ℝ → V 4) (a b : ℝ) : Prop :=
  ∃ y, ∀ t ∈ Icc a b, 0.1 ≤ cylrad (x t) → LiftAt x y t

private theorem Patch.join {b c : ℝ} (h : Patch x a b) (h' : Patch x b c)
    (hab : a ≤ b) (hbc : b ≤ c) : Patch x a c := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨w, hw⟩ := h'
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 0.1 ≤ cylrad (x b) → y =ᶠ[𝓝 b] shiftZ (k * (2 * π)) ∘ w := by
    by_cases hm : 0.1 ≤ cylrad (x b)
    · have h1 := hy b (right_mem_Icc.mpr hab) hm
      have h2 := hw b (left_mem_Icc.mpr hbc) hm
      obtain ⟨k, he⟩ := (polar_eq_polar_iff h2.mem h1.mem).mp (h2.eq.trans h1.eq.symm)
      exact ⟨k, fun _ => h1.local_eq (h2.shift k) he⟩
    · exact ⟨0, fun hc => (hm hc).elim⟩
  refine ⟨fun t => if t ≤ b then y t else shiftZ (k * (2 * π)) (w t), fun t ht hm => ?_⟩
  rcases le_or_gt t b with h|h
  · apply (hy t ⟨ht.1,h⟩ hm).congr
    rcases h.lt_or_eq with h|rfl
    · filter_upwards [eventually_lt_nhds h] with s hs using ite_eq_left hs.le
    · filter_upwards [hk hm] with s hs
      split
      · rfl
      exact hs.symm
  · apply ((hw t ⟨h.le,ht.2⟩ hm).shift k).congr
    filter_upwards [eventually_gt_nhds h] with s hs using ite_eq_right hs.not_ge

private theorem patching {b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, DifferentiableAt ℝ x t) : Patch x a b := by
  have loc t (ht : t ∈ Icc a b) :
      ∃ y, ∀ᶠ s in 𝓝 t, s ∈ Icc a b → 0.1 ≤ cylrad (x s) → LiftAt x y s := by
    by_cases h : 0.1 ≤ cylrad (x t)
    · obtain ⟨z, _, hm⟩ := exists_target (h.trans_lt' (by norm_num))
      refine ⟨polarInv z ∘ x, ?_⟩
      have ev {u} (hu) (hm : x u ∈ polarTarget z) : ∀ᶠ s in 𝓝 u, x s ∈ polarTarget z :=
        (hx _ hu).continuousAt (isOpen_polarTarget.mem_nhds hm)
      filter_upwards [ev ht hm] with s hs hs' _
      refine ⟨((contDiffAt_polarInv hs).differentiableAt (by decide)).comp s (hx s hs'),
        (polarInv_maps hs).1, ?_⟩
      filter_upwards [ev hs' hs] with r hr using polar_polarInv hr
    · use 0
      have hc := continuous_cylrad.continuousAt.comp (hx t ht).continuousAt
      filter_upwards [hc.eventually (eventually_lt_nhds (not_le.mp h))]
        with s hs _ hm using (hs.not_ge hm).elim
  let S := {t | t ∈ Icc a b ∧ Patch x a t}
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hstart : a ∈ S := by
    obtain ⟨y, hy⟩ := loc a ha
    refine ⟨ha, y, fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]
    exact hy.self_of_nhds ha
  have hne : S.Nonempty := ⟨a, hstart⟩
  have hb : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
  have hsup : sSup S ∈ Icc a b :=
    ⟨le_csSup hb hstart, csSup_le hne (fun _ ht => ht.1.2)⟩
  obtain ⟨y, hy⟩ := loc _ hsup
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hy
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_lt_csSup hne hlu.1
  obtain ⟨r, hr, hr'⟩ := exists_between hlu.2
  let c := min b r
  have htc : t ≤ c := (le_csSup hb ht).trans (le_min hsup.2 hr.le)
  have hcb : c ≤ b := min_le_left _ _
  have hcu : c < u := (min_le_right ..).trans_lt hr'
  have hc : c ∈ S :=
    ⟨⟨ht.1.1.trans htc, hcb⟩, ht.2.join
      ⟨y, fun _ hs => hsub ⟨ht'.trans_le hs.1, hs.2.trans_lt hcu⟩
        ⟨ht.1.1.trans hs.1, hs.2.trans hcb⟩⟩ ht.1.1 htc⟩
  have he : c = b := (min_choice b r).resolve_right ((le_csSup hb hc).trans_lt hr).ne
  exact ((show b ∈ S by rw [← he]; exact hc)).2

theorem meridian {b : ℝ} (hab : a ≤ b) (hx : ∀ t ∈ Icc a b, DifferentiableAt ℝ x t) :
    ∃ (y : ℝ → V 4) (C : ℝ), ∀ t ∈ Icc a b, 0.1 ≤ cylrad (x t) →
      LiftAt x y t ∧ |y t 1| ≤ C := by
  obtain ⟨y, hy⟩ := patching hab hx
  have hc : ContinuousOn (cylrad ∘ x) (Icc a b) :=
    continuous_cylrad.comp_continuousOn fun _ ht => (hx _ ht).continuousAt.continuousWithinAt
  have hk : IsCompact (Icc a b ∩ (cylrad ∘ x) ⁻¹' Ici 0.1) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨C, hC⟩ := (hk.image_of_continuousOn (f := fun t => |y t 1|) fun _ ht =>
    (((continuous_apply 1).continuousAt.comp
      (hy _ ht.1 ht.2).diff.continuousAt).abs).continuousWithinAt).bddAbove
  exact ⟨y, C, fun _ ht hm => ⟨hy _ ht hm, hC ⟨_, ⟨ht,hm⟩,rfl⟩⟩⟩

/-! ### Freezing the windows

Combine the hypotheses with a capture to choose a hierarchy and one
pair of windows (low/high). Since the bounds only need to work on this
single experiment, there is no need to extend either integral to
infinite time.
-/

def RingSet : Set (V 4) := {z | |rad (sp z) - 3| ≤ 0.09}

/-- Pointwise errors in the localization test. -/
def Almost (g : Field4) (b : ℝ) (z : ℝ → Pt) (t : ℝ) : Prop :=
  (z t).1 ∈ Band ∧ (z t).2 ≠ 0 ∧
  ∃ v : Pt, HasDerivAt z v t ∧ v.1 0 = 1 ∧
    ‖v.1 - (flow g (z t)).1‖ ≤ b ∧
    ‖v.2 - (flow g (z t)).2‖ ≤ b * rad (z t).2

structure Window where
  ε : ℝ
  s : ℝ
  η : ℝ
  g : Field4
  μ : ℝ
  T : ℝ
  B : ℝ
  ts : ℝ
  x : ℝ → V 4
  v : ℝ → V 4
  l : ℝ → ℝ
  K : ℝ
  A : ℝ
  Y : Pt → ℝ
  y : ℝ → V 4
  L : ℝ
  G : Pt → V 3

namespace Window
variable (w : Window)

def U (t : ℝ) : ℝ := w.v t 0
def start : ℝ := w.ts + w.T
def stop : ℝ := w.A * w.K ^ 4
def bar : ℝ := w.A * w.K
def interval : Set ℝ := Icc w.start w.stop

instance : Nonempty Window :=
  ⟨⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩

structure Good : Prop where
  whirls : Whirls w.ε w.s w.η w.g
  T : 0 < w.T
  B : 1 ≤ w.B
  big : w.ε⁻¹ ≤ w.B
  μ : 0 ≤ w.μ
  mass : w.μ ≤ w.B
  bound : ∀ z ∈ Band, jnorm 1 w.g z ≤ w.B
  moon : ∀ z, (∀ t, |t| ≤ w.T → Almost w.g w.B⁻¹ z t) → Cone w.s w.η (z 0)
  tail : FastTail w.g RingSet w.μ (w.B ^ 4) w.ts w.x w.v w.l
  K : w.B ^ 4 ≤ w.K
  initial : w.B * w.U w.start ≤ w.K
  start : w.start ≤ w.K
  A : 1 ≤ w.A
  low : ∀ z : Pt, Cone w.s w.η z → 0.0001 ≤ R w.s z.1 → R w.s z.1 ≤ 0.102 →
    |z.1 0| ≤ w.stop → rad z.2 = 1 → LowAt w.s w.B w.A (w.K ^ 4) w.g w.Y z
  L : w.stop ≤ w.L
  lift : ∀ t ∈ w.interval, 0.1 ≤ cylrad (w.x t) → LiftAt w.x w.y t ∧ |w.y t 1| ≤ w.L
  high : ∀ z : Pt, z.1 ∈ polarDom → z.1 2 = 3 → z.2 1 = 0 → J z = 1 →
    z.2 0 ≤ -0.097 → |z.1 0| ≤ w.L → |z.1 1| ≤ w.L →
    HighAt w.ε w.s w.L w.g w.G z

end Window

theorem Whirls.window {ε s η : ℝ} (h : Whirls ε s η g) (ho : ClockOK g RingSet)
    (hc : ¬ NoCapture g RingSet (fun z => z 0)) :
    ∃ w : Window, w.Good ∧ w.ε = ε := by
  obtain ⟨μ, hμ, hfast⟩ := ho.fast hc
  obtain ⟨C, hC⟩ := h.world.bounded
  obtain ⟨T, hT, d, hd, hm⟩ := h.moon
  obtain ⟨b, hb, hlo⟩ := h.low
  obtain ⟨B, hb', hε, hμ', hC', hd'⟩ :
      ∃ B, b ≤ B ∧ ε⁻¹ ≤ B ∧ μ ≤ B ∧ C ≤ B ∧ d⁻¹ ≤ B := by
    simp only [← max_le_iff]
    exact ⟨_, le_rfl⟩
  have hB := hb.trans hb'
  have hB4 : 1 ≤ B ^ 4 := one_le_pow₀ hB
  obtain ⟨ts, x, v, l, ht⟩ := hfast _ (lt_of_lt_of_le zero_lt_one hB4)
  obtain ⟨K, hK, hu, hs⟩ : ∃ K, B ^ 4 ≤ K ∧ B * v (ts + T) 0 ≤ K ∧ ts + T ≤ K := by
    simp only [← max_le_iff]
    exact ⟨_, le_rfl⟩
  have hK1 := hB4.trans hK
  obtain ⟨A, hA, Y, hY⟩ := hlo (K ^ 4) (one_le_pow₀ hK1)
  have hw : K ≤ A * K ^ 4 :=
    (le_self_pow₀ hK1 (by decide : 4 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hA)
  obtain ⟨y, D, hy⟩ := meridian (hs.trans hw)
    (fun _ hm => (ht.runs ((le_add_of_nonneg_right hT.le).trans hm.1)).dx.differentiableAt)
  let L := max (A * K ^ 4) D
  obtain ⟨G, hG⟩ := h.high L ((hK1.trans hw).trans (le_max_left ..))
  refine ⟨⟨ε,s,η,g,μ,T,B,ts,x,v,l,K,A,Y,y,L,G⟩,
    ⟨h, hT, hB, hε, hμ, hμ', fun z hz => (hC z hz).trans hC', ?_, ht, hK, hu, hs,
      hA, ?_, le_max_left .., ?_, hG⟩, rfl⟩
  · intro z hz
    refine hm z fun t htm => ?_
    obtain ⟨hz, hn, v, dv, e, e₁, e₂⟩ := hz t htm
    have hle : B⁻¹ ≤ d := (inv_anti₀ (by positivity) hd').trans_eq (inv_inv _)
    exact ⟨hz, hn, v, dv, e, e₁.trans hle, e₂.trans
      (mul_le_mul_of_nonneg_right hle (rad_nonneg _))⟩
  · intro z h1 h2 h3 h4 h5
    have q := hY z h1 h2 h3 h4 h5
    exact { q with lower := (inv_anti₀ (by linarith only [hb]) hb').trans q.lower }
  · intro t h1 h2
    exact ⟨(hy t h1 h2).1, (hy t h1 h2).2.trans (le_max_right ..)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon
