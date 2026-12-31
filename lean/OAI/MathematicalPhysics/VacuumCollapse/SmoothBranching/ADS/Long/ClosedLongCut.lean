module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long.ClosedLong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Re-cutting inside the solution

Here we construct the chart and analyze bottom matching, for both
cases of `Long.Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions

open Cartan Static Quiet _root_.Filter _root_.Set _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {p : V 4} {f g : V 4 → ℝ}

lemma cd_t : ContDiff ℝ ∞ (fun p : V 4 => p 0) := contDiff_apply ..

lemma dot_df (f : V 4 → ℝ) (p v : V 4) : df f p ⬝ᵥ v = fderiv ℝ f p v := by
  rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
  rfl

lemma df_proj {f : V 4 → V 4} (hf : DifferentiableAt ℝ f p) :
    (jacmat f p)ᵀ *ᵥ dt = df (fun q => f q 0) p := by
  rw [dt, mulVec_single_one]
  ext i
  rw [col_apply, transpose_apply, jacmat_apply]
  exact (pd_apply hf 0).symm

lemma df_congr (e : f =ᶠ[𝓝 p] g) : df f p = df g p :=
  funext fun _ => e.pd_eq

lemma cd_df (h : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (df f) p :=
  contDiffAt_pi.mpr fun i => h.pd i le_rfl

lemma dt_zero : dt 0 = 1 := Pi.single_eq_same ..

lemma vertical (cd : ContDiff ℝ ∞ f) (x : V 3) (t : ℝ) :
    HasDerivAt (fun s => f (tx s x)) (fderiv ℝ f (tx t x) dt) t := by
  have e : tx 1 (0 : V 3) = dt := by
    ext i
    cases i using Fin.cases <;> simp [dt]
  rw [← e]
  exact (cd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ <|
    (hasDerivAt_id' t).tx (hasDerivAt_const _ _)

lemma NullPair.sliced {g : Mat 4 4} (h : NullPair g) (l : Lorentz g) : Sliced g := by
  rcases h with ⟨-, v, vv, k, kp, ww, vw⟩
  let w := dt - k • v
  change bil g⁻¹ v v = 0 at vv
  change bil g⁻¹ w w = 0 at ww
  refine ⟨l, ?_⟩
  rw [← bil_single g⁻¹]
  change bil g⁻¹ dt dt < 0
  rw [← show w + k • v = dt from sub_add_cancel ..,
    bil_add_left, bil_add_right, bil_add_right,
    bil_smul_right, bil_smul_left, bil_smul_left, bil_smul_right,
    ww, vv, mul_zero, mul_zero, add_zero, zero_add, l.inv.bil_comm w v]
  have e : k * bil g⁻¹ v w < 0 := mul_neg_of_pos_of_neg kp vw
  exact add_neg e e

namespace Region

/-! ## The cut and gap coordinate -/

variable {b : Region} {d : Data} {x : V 3}

def drop (b : Region) (x : V 3) : ℝ :=
  if b.R ≤ rad x then F 1 x - B 1 b.R x else 0

def gap (b : Region) (p : V 4) : ℝ :=
  b.s p - b.drop (sp p)

def lower (b : Region) (p : V 4) : V 4 :=
  tx (b.gap p) (sp p)

@[simp] lemma sp_lower (b : Region) (p : V 4) : sp (b.lower p) = sp p := sp_tx ..
lemma lower_zero (b : Region) (p : V 4) : b.lower p 0 = b.gap p := rfl

lemma ρ_cont : Continuous ρ := continuous_rad.comp continuous_sp

structure Gird (b : Region) (d : Data) : Prop extends b.Whole d where
  inside {p : V 4} : p ∈ b.K → 0 ≤ b.s p

lemma Whole.s_pos (h : b.Whole d) (hp : 0 < p 0) : 0 < b.s p :=
  mul_pos (h.L_pos _) (sub_pos.mpr ((h.H_nonpos _).trans_lt hp))

lemma Cone.gird (h : b.Cone d) : b.Gird d where
  toWhole := h.toWhole
  inside {p} hp := by
    by_cases e : p = b.v
    · exact e ▸ (h.s_pos h.vertex_box).le
    · exact ((h.shape hp e).self_of_nhds.mp hp).1

lemma Top.gird (h : b.Top d) : b.Gird d :=
  ⟨h.toWhole, fun hp => ((h.shape hp).self_of_nhds.mp hp).1⟩

namespace Gird
open Cone.Extensions

variable (h : b.Gird d)
include h

lemma radius_pos : 0 < b.R := (by norm_num : (0 : ℝ) < 20000).trans h.radius

lemma outer (r : b.R ≤ rad x) : Outer 1 x :=
  ⟨zero_le_one, by simpa only [mul_one] using h.radius.trans_le r⟩

lemma sliced (hp : p ∈ b.K) : Sliced (b.c.g p) := by
  rcases lt_or_ge (p 0) 0 with n|n
  · exact (h.wedge hp n).sliced (h.regular hp).self_of_nhds.1
  · exact h.time hp n

lemma eventually_sliced (hp : p ∈ b.K) : ∀ᶠ q in 𝓝 p, Sliced (b.c.g q) :=
  (h.regular hp).self_of_nhds.2.1.continuousAt.tendsto.eventually_sliced
    (h.sliced hp) ((h.regular hp).mono fun _ g => g.1.isSymm)

lemma drop_near (r : rad x ≤ b.R) : b.drop =ᶠ[𝓝 x] fun _ => 0 := by
  have rx : rad x < 2 * b.R :=
    r.trans_lt (by rw [two_mul]; exact lt_add_of_pos_right _ h.radius_pos)
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds rx)] with y ry
  unfold drop
  split
  · rename_i yr
    rw [B_eq_F (h.outer yr).rad_pos ry.le, sub_self]
  · rfl

lemma drop_far (r : b.R ≤ rad x) :
    b.drop =ᶠ[𝓝 x] fun y => F 1 y - B 1 b.R y := by
  filter_upwards [(h.outer r).eventually] with y ry
  unfold drop
  split
  · rfl
  · rename_i s
    have e : rad y ≤ 2 * b.R :=
      (lt_of_not_ge s).le.trans (by rw [two_mul]; exact le_add_of_nonneg_right h.radius_pos.le)
    rw [B_eq_F ry.rad_pos e, sub_self]

lemma gap_near (r : ρ p ≤ b.R) : b.gap =ᶠ[𝓝 p] b.s := by
  filter_upwards [continuous_sp.continuousAt.eventually (h.drop_near r)] with q e
  rw [gap, e, sub_zero]

lemma far_eq (r : b.R ≤ ρ p) : b.far =ᶠ[𝓝 p] bend 1 b.R ∘ b.lower := by
  filter_upwards [continuous_sp.continuousAt.eventually (h.drop_far r)] with q e
  rw [far, Function.comp_apply, bend, sp_lower, lower_zero, gap, e]
  congr 1
  abel

lemma cd_s : ContDiff ℝ ∞ b.s :=
  (h.cd_L.comp contDiff_sp).mul (cd_t.sub (h.cd_H.comp contDiff_sp))

lemma cut_far (r : b.R ≤ ρ p) : 0 ≤ b.gap p ↔ b.far p 0 ≤ B 1 b.R (sp p) := by
  rw [(h.far_eq r).eq_of_nhds, Function.comp_apply, bend_zero, sp_lower, lower_zero,
    sub_le_self_iff]

lemma mem_cut : p ∈ b.cut ↔ p ∈ b.K ∧ 0 ≤ b.gap p := by
  refine ⟨fun hp => ⟨hp.1, ?_⟩, fun hp => ⟨hp.1, fun r => (h.cut_far r).mp hp.2⟩⟩
  rcases le_total b.R (ρ p) with r|r
  · exact (h.cut_far r).mpr (hp.2 r)
  · rw [(h.gap_near r).eq_of_nhds]
    exact h.inside hp.1

lemma keeps (hp : p ∈ b.K) (t : 0 ≤ p 0) : p ∈ b.cut :=
  ⟨hp, fun r => ((h.far_wedge hp r).not_ge t).elim⟩

lemma gap_pos (hp : p ∈ b.K) (t : 0 < p 0) : 0 < b.gap p := by
  have r : ρ p < b.R := lt_of_not_ge fun r => (h.far_wedge hp r).not_ge t.le
  rw [(h.gap_near r.le).eq_of_nhds]
  exact h.s_pos t

variable [Static.API]

lemma cd_drop : ContDiff ℝ ∞ b.drop := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases le_total b.R (rad x) with r|r
  · have o := (h.outer r).outerFacts
    exact (o.F_smooth.cd.sub (o.B_cd _)).congr_of_eventuallyEq (h.drop_far r)
  · exact contDiffAt_const.congr_of_eventuallyEq (h.drop_near r)

lemma cd_gap : ContDiff ℝ ∞ b.gap := h.cd_s.sub (h.cd_drop.comp contDiff_sp)

lemma cd_lower : ContDiff ℝ ∞ b.lower := h.cd_gap.tx contDiff_sp

lemma d_gap (p : V 4) : fderiv ℝ b.gap p dt = b.L (sp p) := by
  have e := vertical h.cd_gap (sp p) (p 0)
  simp only [tx_sp, gap, s, tx_zero, sp_tx] at e
  exact e.unique (by
    have y := (hasDerivAt_id' (p 0)).sub_const (b.H (sp p))
    simpa only [mul_one] using
      (y.const_mul (b.L (sp p))).sub_const (b.drop (sp p)))

lemma gap_le_s (p : V 4) : b.gap p ≤ b.s p := by
  rw [gap, sub_le_self_iff, drop]
  split
  · rename_i r
    exact sub_nonneg.mpr ((h.outer r).outerFacts.B_le_F _)
  · exact le_rfl

lemma cut_radius (hp : p ∈ b.cut) : ρ p ≤ 10 * b.R := by
  rcases le_total b.R (ρ p) with r|r
  · have y := ((h.far_shape r).mp hp.1).1.trans (hp.2 r)
    exact ((h.outer r).outerFacts.B_nonneg _).mp y
  · exact r.trans (le_mul_of_one_le_left h.radius_pos.le (by norm_num))

lemma cut_compact : IsCompact b.cut := by
  have s : b.cut = {p ∈ b.K | ρ p ≤ 10 * b.R} ∩ {p | 0 ≤ b.gap p} :=
    Set.ext fun _ => ⟨fun hp => ⟨⟨hp.1, h.cut_radius hp⟩, (h.mem_cut.mp hp).2⟩,
      fun hp => h.mem_cut.mpr ⟨hp.1.1, hp.2⟩⟩
  rw [s]
  exact h.compact_part.inter_right (isClosed_le continuous_const h.cd_gap.continuous)

lemma lower_point (r : rad x ≤ 10 * b.R) : ∃ p ∈ b.cut, b.lower p = tx 0 x := by
  rcases le_total (rad x) b.R with r'|r'
  · let p := tx (b.H x) x
    have xp : sp p = x := sp_tx ..
    have g : b.gap p = 0 := by rw [gap, s, xp, (h.drop_near r').eq_of_nhds]; simp [p]
    exact ⟨p, h.mem_cut.mpr ⟨h.horizontal _, g.ge⟩, by rw [lower, g, xp]⟩
  · let p := tx (b.drop x / b.L x + b.H x) x
    have xp : sp p = x := sp_tx ..
    have g : b.gap p = 0 := by
      simp [gap, s, p, mul_div_cancel₀ _ (h.L_pos x).ne']
    have f : b.lower p = tx 0 x := by rw [lower, g, xp]
    have yr : b.R ≤ ρ p := by rw [ρ, xp]; exact r'
    refine ⟨p, h.mem_cut.mpr ⟨(h.far_shape yr).mpr ?_, g.ge⟩, f⟩
    rw [(h.far_eq yr).eq_of_nhds, Function.comp_apply, bend_zero, sp_lower, lower_zero,
      g, xp, sub_zero]
    have o := (h.outer r').outerFacts
    exact ⟨(o.B_nonneg _).mpr r, o.B_le_F _⟩

/-! Inner bottom inverse and far bottom fields. -/

omit [Static.API] in
lemma lower_inner (r : ρ p ≤ b.R) : ∀ᶠ q in 𝓝 p, b.atHeight (b.lower q) = q := by
  filter_upwards [h.gap_near r] with q e
  rw [atHeight, sp_lower, lower_zero, e, s,
    mul_div_cancel_left₀ _ (h.L_pos _).ne', sub_add_cancel]
  simp

lemma match_far (hp : p ∈ b.K) (r : b.R ≤ ρ p) :
    b.c.g =ᶠ[𝓝 p] Coord.pullback b.lower (edge 1 b.R).g ∧
    b.c.Ω =ᶠ[𝓝 p] (edge 1 b.R).Ω ∘ b.lower := by
  constructor
  · apply (h.far_model hp r).1.trans
    filter_upwards [(h.far_eq r).eventuallyEq_nhds,
      continuous_sp.continuousAt.eventually (h.outer r).eventually] with q e oq
    have cb := API.bend_cd b.R (by rwa [sp_lower] : Outer 1 (sp (b.lower q)))
    simp only [farMetric, edge, edgeMetric, Coord.pullback, smul_pull, e.eq_of_nhds,
      e.jacmat_eq, Function.comp_apply,
      jacmat_comp (cb.differentiableAt (by decide))
        (h.cd_lower.differentiable (by decide) q), pull_mul]
  · apply (h.far_model hp r).2.trans
    filter_upwards [h.far_eq r] with q e
    rw [farΩ, e]; rfl

/-! Bottom spacelikeness and coorientation. -/

lemma gap_timelike_far (hp : p ∈ b.K) (z : b.gap p = 0) (r : b.R ≤ ρ p) :
    bil (b.c.g p)⁻¹ (df b.gap p) (df b.gap p) < 0 := by
  have m := (h.match_far hp r).1.eq_of_nhds
  rw [Coord.pullback] at m
  have d := (h.sliced hp).det_ne
  rw [m, det_pull] at d
  have j : (jacmat b.lower p).det ≠ 0 :=
    fun e => d (by rw [e]; simp)
  have e : (jacmat b.lower p)ᵀ *ᵥ dt = df b.gap p :=
    df_proj (h.cd_lower.differentiable (by decide) _)
  rw [m, ← e, bil_inv_pull _ j, dt, bil_single]
  suffices Sliced ((edge 1 b.R).g (b.lower p)) from this.inv_neg
  refine Sliced.smul (Static.API.sliced_bend ?_ h.radius_pos ?_ z.le) ?_
  · rw [lower, z]
    exact (h.outer r).outerFacts.bend_zone h.radius_pos.le
  · change 0 ≤ (bend 1 b.R ∘ b.lower) p 0
    rw [← (h.far_eq r).eq_of_nhds]
    exact ((h.far_shape r).mp hp).1
  · apply sq_pos_of_ne_zero
    intro zero
    apply d
    simp only [edge, edgeMetric, zero]
    simp

lemma temporal_gap (hp : p ∈ b.K) (z : b.gap p = 0) :
    (SmoothBranching.Cone.ofSlice (b.c.g p)).temporal (df b.gap p) := by
  have sl := h.sliced hp
  rcases le_total b.R (ρ p) with r|r
  · rcases sl.good.temporal_or_neg (h.gap_timelike_far hp z r) with v|v
    · exact v
    · have ca := (h.wedge hp (h.far_wedge hp r)).1
      have vf := v.mono dt (sl.causal_iff.mpr ⟨ca.le, dt_zero.ge.trans' zero_le_one⟩)
      rw [neg_dotProduct, dot_df, h.d_gap, Left.nonneg_neg_iff] at vf
      exact ((h.L_pos _).not_ge vf).elim
  · rw [df_congr (h.gap_near r)]
    have s := h.normal (((h.gap_near r).eq_of_nhds).symm.trans z)
    rcases sl.good.temporal_or_neg s.1 with v|v
    · exact v
    · have o : bil (b.c.g p)⁻¹ dt (-(df b.s p)) < 0 :=
        sl.good.temporal_bil sl.temporal v
      rw [bil_neg_right, neg_neg_iff_pos] at o
      exact (o.not_ge s.2.le).elim

lemma temporal_near (hp : p ∈ b.K) (z : b.gap p = 0) :
    ∀ᶠ q in 𝓝 p, (SmoothBranching.Cone.ofSlice (b.c.g q)).temporal (df b.gap q) := by
  have r := h.regular hp
  have t := r.self_of_nhds.2.1.continuousAt.tendsto.cone_ofSlice
    (h.sliced hp) (r.mono fun _ g => g.1.isSymm)
  exact t.eventually_temporal (cd_df h.cd_gap.contDiffAt).continuousAt.tendsto
    (h.temporal_gap hp z)

end Gird
end Region

/-! ## Fiber-preserving diffeomorphisms -/

def shift (f : V 4 → ℝ) (p : V 4) : V 4 := tx (f p) (sp p)

lemma shift_cd (cd : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (shift f) := cd.tx contDiff_sp

lemma line_bijective {f : ℝ → ℝ} (d : Differentiable ℝ f)
    {c : ℝ} (cp : 0 < c) (h : ∀ t, c ≤ deriv f t) : Function.Bijective f := by
  refine ⟨(strictMono_of_deriv_pos fun t => cp.trans_le (h t)).injective, fun y => ?_⟩
  let r := |y - f 0| / c
  have rn : 0 ≤ r := div_nonneg (abs_nonneg _) cp.le
  have a := mul_sub_le_image_sub_of_le_deriv d h (neg_nonpos.mpr rn)
  have b := mul_sub_le_image_sub_of_le_deriv d h rn
  have e : c * r = |y - f 0| := mul_div_cancel₀ _ cp.ne'
  rw [zero_sub, neg_neg, e] at a
  rw [sub_zero, e] at b
  apply intermediate_value_univ (-r) r d.continuous
  exact ⟨by linarith only [a, neg_le_abs (y - f 0)], by linarith only [b, le_abs_self (y - f 0)]⟩

def Rise (f : V 4 → ℝ) : Prop :=
  ∀ x : V 3, ∃ c : ℝ, 0 < c ∧ ∀ p, sp p = x → c ≤ fderiv ℝ f p dt

lemma shift_bijective (cd : ContDiff ℝ ∞ f) (r : Rise f) : Function.Bijective (shift f) := by
  have l (x : V 3) : Function.Bijective (fun t => f (tx t x)) := by
    obtain ⟨c, cp, m⟩ := r x
    apply line_bijective (fun t => (vertical cd _ t).differentiableAt) cp
    exact fun t => (vertical cd _ t).deriv.ge.trans' (m _ (sp_tx ..))
  constructor
  · intro p q e
    have t : f p = f q := congrFun e 0
    have x : sp p = sp q := by simpa only [shift, sp_tx] using congrArg sp e
    have a : p 0 = q 0 := (l (sp p)).1 (by beta_reduce; rw [tx_sp, x, tx_sp]; exact t)
    exact (tx_sp p).symm.trans (by rw [a, x, tx_sp])
  · intro p
    obtain ⟨t, e⟩ := (l (sp p)).2 (p 0)
    beta_reduce at e
    exact ⟨tx t (sp p), by rw [shift, e, sp_tx, tx_sp]⟩

lemma shift_injective_d (cd : ContDiff ℝ ∞ f) (r : Rise f) (p : V 4) :
    Function.Injective (fderiv ℝ (shift f) p) := by
  obtain ⟨c, cp, m⟩ := r (sp p)
  have a := cp.trans_le (m p rfl)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have k (i : Fin 4) : fderiv ℝ (fun q => shift f q i) p v = 0 := by
    rw [fderiv_apply ((shift_cd cd).differentiable (by decide) p),
      ContinuousLinearMap.comp_apply, hv, map_zero]
  have w : v = v 0 • dt := by
    ext i
    cases i using Fin.cases with
    | zero => simp [dt]
    | succ j =>
      have s := k j.succ
      simp only [shift, tx_succ, sp] at s
      change fderiv ℝ (ContinuousLinearMap.proj j.succ : V 4 →L[ℝ] ℝ) p v = 0 at s
      rw [ContinuousLinearMap.fderiv] at s
      simpa [dt] using s
  have z : fderiv ℝ f p v = 0 := k 0
  rw [w, map_smul, smul_eq_mul] at z
  exact w.trans (by rw [(mul_eq_zero.mp z).resolve_right a.ne', zero_smul])

lemma equiv_cdi {e : V 4 ≃ V 4} (cd : ContDiff ℝ ∞ e)
    (inj : ∀ p, Function.Injective (fderiv ℝ e p)) : ContDiff ℝ ∞ e.symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  obtain ⟨p, rfl⟩ := e.surjective q
  let l := fderiv ℝ (⇑e) p
  let j := ContinuousLinearEquiv.ofBijective l (LinearMap.ker_eq_bot.mpr (inj p))
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (inj p)))
  have d : HasFDerivAt (⇑e) (j : V 4 →L[ℝ] V 4) p :=
    (cd.differentiable (by decide) p).hasFDerivAt
  apply (cd.contDiffAt.to_localInverse d (by decide)).congr_of_eventuallyEq
  exact (cd.contDiffAt.hasStrictFDerivAt' d (by decide)).eventually_right_inverse.mono fun y hy =>
    e.injective ((e.apply_symm_apply y).trans hy.symm)

/-! ## Smooth min -/

def slope (δ t : ℝ) : ℝ := 1 - Real.smoothTransition (t / δ)

def ramp (δ z : ℝ) : ℝ := ∫ t in (0:ℝ)..z, slope δ t

def blend (δ : ℝ) (f g : V 4 → ℝ) (p : V 4) : ℝ :=
  g p + ramp δ (f p - g p)

variable {δ : ℝ}

lemma slope_cd (δ : ℝ) : ContDiff ℝ ∞ (slope δ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))

lemma slope_nn (δ t : ℝ) : 0 ≤ slope δ t :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma slope_le (δ t : ℝ) : slope δ t ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

lemma slope_zero (hp : 0 < δ) {t : ℝ} (h : δ ≤ t) : slope δ t = 0 :=
  sub_eq_zero.mpr (Real.smoothTransition.one_of_one_le ((one_le_div hp).mpr h)).symm

lemma ramp_deriv (δ t : ℝ) : HasDerivAt (ramp δ) (slope δ t) t :=
  let c := (slope_cd δ).continuous
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

lemma ramp_cd (δ : ℝ) : ContDiff ℝ ∞ (ramp δ) := by
  have e : deriv (ramp δ) = slope δ := funext fun t => (ramp_deriv _ t).deriv
  rw [contDiff_infty_iff_deriv, e]
  exact ⟨fun t => (ramp_deriv _ t).differentiableAt, slope_cd _⟩

lemma ramp_eq (hp : 0 < δ) {z : ℝ} (h : z ≤ 0) : ramp δ z = z := by
  have e : EqOn (slope δ) (fun _ => 1) (uIcc 0 z) := by
    rw [uIcc_of_ge h]
    intro t ht
    rw [slope, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg ht.2 hp.le), sub_zero]
  rw [ramp, intervalIntegral.integral_congr e, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]

lemma blend_eq (hp : 0 < δ) (h : f p ≤ g p) : blend δ f g p = f p := by
  rw [blend, ramp_eq hp (sub_nonpos.mpr h), add_sub_cancel]

lemma blend_sign (hp : 0 < δ) (h : 0 < g p) :
    (0 ≤ blend δ f g p ↔ 0 ≤ f p) ∧ (0 < blend δ f g p ↔ 0 < f p) := by
  rcases le_total (f p) (g p) with r|r
  · rw [blend_eq hp r]; exact ⟨.rfl, .rfl⟩
  · have m := monotone_of_hasDerivAt_nonneg (ramp_deriv δ) (slope_nn δ)
    have n := m (sub_nonneg.mpr r)
    rw [ramp_eq hp le_rfl] at n
    have y : 0 < blend δ f g p := add_pos_of_pos_of_nonneg h n
    exact ⟨iff_of_true y.le (h.le.trans r), iff_of_true y (h.trans_le r)⟩

lemma blend_cd (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (blend δ f g) :=
  cg.add ((ramp_cd δ).comp (cf.sub cg))

lemma blend_d (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g) (p v : V 4) :
    fderiv ℝ (blend δ f g) p v =
      slope δ (f p - g p) * fderiv ℝ f p v +
      (1 - slope δ (f p - g p)) * fderiv ℝ g p v := by
  have df := (cf.differentiable (by decide) p).hasFDerivAt
  have dg := (cg.differentiable (by decide) p).hasFDerivAt
  have h := dg.add ((ramp_deriv δ _).comp_hasFDerivAt p (df.sub dg))
  change HasFDerivAt (blend δ f g)
    (fderiv ℝ g p + slope δ (f p - g p) • (fderiv ℝ f p - fderiv ℝ g p)) p at h
  rw [h.fderiv, _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, smul_eq_mul]
  ring

lemma min_le_mix (δ t x y : ℝ) : min x y ≤ slope δ t * x + (1 - slope δ t) * y :=
  calc
    _ = slope δ t * min x y + (1 - slope δ t) * min x y := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (slope_nn _ _))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr (slope_le _ _)))

lemma Rise.blend' (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (hf : Rise f) (hg : Rise g) : Rise (blend δ f g) := by
  intro x
  obtain ⟨c, cp, h⟩ := hf x
  obtain ⟨d, dp, k⟩ := hg x
  refine ⟨min c d, lt_min cp dp, fun p e => ?_⟩
  rw [blend_d cf cg]
  exact (min_le_min (h p e) (k p e)).trans (min_le_mix ..)

lemma blend_temporal {c : SmoothBranching.Cone 4} (hp : 0 < δ)
    (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (hf : f p - g p < δ → c.temporal (df f p)) (hg : c.temporal (df g p)) :
    c.temporal (df (blend δ f g) p) := by
  intro v hv nv
  rw [dot_df, blend_d cf cg, ← dot_df, ← dot_df]
  rcases lt_or_ge (f p - g p) δ with y|y
  · exact (lt_min (hf y v hv nv) (hg v hv nv)).trans_le (min_le_mix ..)
  · rw [slope_zero hp y, sub_zero, zero_mul, one_mul, zero_add]
    exact hg v hv nv

/-! ## Retiming -/

def late (c δ : ℝ) (p : V 4) : ℝ := δ * (p 0 - c)

variable {c : ℝ}

lemma late_cd : ContDiff ℝ ∞ (late c δ) :=
  contDiff_const.mul (cd_t.sub contDiff_const)

lemma late_d (c δ : ℝ) (p v : V 4) : fderiv ℝ (late c δ) p v = δ * v 0 := by
  let l : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h : HasFDerivAt (late c δ) (δ • l) p :=
    (l.hasFDerivAt.sub_const c).const_mul δ
  rw [h.fderiv]; rfl

namespace Region

variable {b : Region} {d : Data}

structure Schedule (b : Region) (e : V 4 ≃ V 4) : Prop extends b.Packing e where
  temporal {p : V 4} : p ∈ b.cut →
    (SmoothBranching.Cone.ofSlice (b.c.g p)).temporal (df (fun q => e q 0) p)
  sign {p : V 4} : p ∈ b.cut → ∀ᶠ q in 𝓝 p,
    (0 ≤ e q 0 ↔ 0 ≤ b.gap q) ∧ (0 < e q 0 ↔ 0 < b.gap q)
  fixes {p : V 4} : p ∈ b.cut → b.gap p = 0 → (⇑e) =ᶠ[𝓝 p] b.lower
  late_vertex : 0 < b.gap b.v → ∃ a : ℝ, 0 < a ∧ ∀ᶠ q in 𝓝 b.v,
    ∀ v, fderiv ℝ (fun y => e y 0) q v = a * v 0

namespace Gird

variable [Static.API] (h : b.Gird d)
include h

lemma slack (c : ℝ) (g : 0 < b.gap p) :
    ∀ᶠ z in 𝓝 (0 : ℝ) ×ˢ 𝓝 p, z.1 < b.gap z.2 - late c z.1 z.2 := by
  rw [← nhds_prod_eq]
  have t := continuous_fst (X := ℝ) (Y := V 4)
  exact t.continuousAt.eventually_lt
    (((h.cd_gap.continuous.comp continuous_snd).sub
      (t.mul ((cd_t.continuous.comp continuous_snd).sub continuous_const))).continuousAt)
    (by simpa [late] using g)

lemma slack_v (c : ℝ) : ∀ᶠ δ in 𝓝 (0 : ℝ),
    0 < b.gap b.v → ∀ᶠ q in 𝓝 b.v, δ < b.gap q - late c δ q := by
  by_cases gv : 0 < b.gap b.v
  · exact (h.slack c gv).curry.mono fun _ w _ => w
  · exact .of_forall fun _ z => (gv z).elim

lemma collar (c : ℝ) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ b.cut,
    b.gap p - late c δ p < δ →
    (SmoothBranching.Cone.ofSlice (b.c.g p)).temporal (df b.gap p) := by
  apply h.cut_compact.eventually_all
  intro p hp
  rcases (h.mem_cut.mp hp).2.eq_or_lt with z|z
  · exact (tendsto_snd.eventually (h.temporal_near hp.1 z.symm)).mono fun _ g _ => g
  · exact (h.slack c z).mono fun _ s y => (s.not_gt y).elim

theorem schedule : ∃ e, b.Schedule e := by
  obtain ⟨c', lower⟩ := (h.cut_compact.image cd_t.continuous).bddBelow
  let c := c' - 1
  obtain ⟨δ, ⟨time, vx⟩, dp⟩ := (((h.collar c).and (h.slack_v c)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  change 0 < δ at dp
  have lp {p} (hp : p ∈ b.cut) : 0 < late c δ p := by
    have l : c' ≤ p 0 := lower ⟨p, hp, rfl⟩
    exact mul_pos dp (sub_pos.mpr ((sub_one_lt c').trans_le l))
  let f := blend δ b.gap (late c δ)
  have cf : ContDiff ℝ ∞ f := blend_cd h.cd_gap late_cd
  have r : Rise f := by
    apply Rise.blend' h.cd_gap late_cd
    · exact fun x => ⟨_, h.L_pos x, fun p e => by rw [h.d_gap, e]⟩
    · exact fun _ => ⟨_, dp, fun p _ => by rw [late_d, dt_zero, mul_one]⟩
  let e : V 4 ≃ V 4 := Equiv.ofBijective _ (shift_bijective cf r)
  refine ⟨e, ⟨⟨shift_cd cf, equiv_cdi (e := e) (shift_cd cf) (shift_injective_d cf r),
    fun p => sp_tx _ _, h.keeps⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    apply blend_temporal dp h.cd_gap late_cd (time p hp)
    intro v w nv
    rw [dot_df, late_d]
    exact mul_pos dp ((h.sliced hp.1).causal_pos w nv)
  · intro p hp
    filter_upwards [late_cd.continuous.continuousAt.eventually
      (lt_mem_nhds (lp hp))] with q y
    exact blend_sign (f := b.gap) dp y
  · intro p hp z
    filter_upwards [h.cd_gap.continuous.continuousAt.eventually_lt
      late_cd.continuous.continuousAt (z.trans_lt (lp hp))] with q y
    exact congrArg (fun t => tx t (sp q)) (blend_eq dp y.le)
  · intro z
    refine ⟨δ, dp, (vx z).mono fun q y v => ?_⟩
    change fderiv ℝ (blend δ b.gap (late c δ)) q v = _
    rw [blend_d h.cd_gap late_cd, slope_zero dp y.le, late_d,
      zero_mul, sub_zero, one_mul, zero_add]

end Gird

end Region

/-! ## Chart calculus -/

variable {y : V 4 → V 4}

lemma df_comp (cf : DifferentiableAt ℝ f (y p)) (cy : DifferentiableAt ℝ y p) :
    df (f ∘ y) p = (jacmat y p)ᵀ *ᵥ df f (y p) := by
  ext i
  rw [df, pd_comp cf cy, ← dot_df, dotProduct_comm]
  rfl

lemma crit_df (z : fderiv ℝ f p = 0) : df f p = 0 := by
  ext i
  simp only [df, pd, z, _root_.zero_apply, Pi.zero_apply]

lemma hess_crit (cf : ContDiffAt ℝ ∞ f p) (z : fderiv ℝ f p = 0) (m) :
    Coord.hessian m f p = (jacmat (df f) p)ᵀ := by
  have zz (i) : pd i f p = 0 := congrFun (crit_df z) i
  ext i j
  rw [Coord.hessian, of_apply, transpose_apply, jacmat_apply,
    ← pd_apply ((cd_df cf).differentiableAt (by decide))]
  simp only [df, zz, mul_zero, Finset.sum_const_zero, sub_zero]

lemma jac_mulVec {a : V 4 → Mat 4 4} (da : DifferentiableAt ℝ a p)
    (dy : DifferentiableAt ℝ y p) (z : y p = 0) :
    jacmat (fun q => a q *ᵥ y q) p = a p * jacmat y p := by
  ext i j
  rw [jacmat_apply, pd_matrix_mulVec da dy, z, mulVec_zero, zero_add]
  rfl

lemma crit_comp (cf : ContDiffAt ℝ ∞ f (y p)) (cy : ContDiffAt ℝ ∞ y p)
    (z : fderiv ℝ f (y p) = 0) : fderiv ℝ (f ∘ y) p = 0 := by
  rw [fderiv_comp p (cf.differentiableAt (by decide)) (cy.differentiableAt (by decide)),
    z, ContinuousLinearMap.zero_comp]

lemma hess_crit_comp (cf : ContDiffAt ℝ ∞ f (y p)) (cy : ContDiffAt ℝ ∞ y p)
    (z : fderiv ℝ f (y p) = 0) (m n) :
    Coord.hessian m (f ∘ y) p = pull (Coord.hessian n f (y p)) (jacmat y p) := by
  have one : (1 : ℕ∞ω) ≤ ∞ := by decide
  have e : df (f ∘ y) =ᶠ[𝓝 p] fun q => (jacmat y q)ᵀ *ᵥ (df f ∘ y) q := by
    filter_upwards [cy.continuousAt.eventually ((cf.of_le one).eventually (by decide)),
      (cy.of_le one).eventually (by decide)] with q u v
    exact df_comp (u.differentiableAt (by decide)) (v.differentiableAt (by decide))
  have j := (cy.jacmat (r := ∞) le_rfl).matrix_transpose
  have d := (cd_df cf).differentiableAt (by decide)
  have dy := cy.differentiableAt (by decide)
  rw [hess_crit (cf.comp _ cy) (crit_comp cf cy z), hess_crit cf z,
    e.jacmat_eq, jac_mulVec (j.differentiableAt (by decide)) (d.comp _ dy) (crit_df z),
    jacmat_comp d dy, transpose_mul, transpose_mul, transpose_transpose, pull]

namespace Region

variable {b : Region} {d : Data} {e : V 4 ≃ V 4} {q : V 4} {x : V 3}

lemma box_mem : q ∈ (b.box e).K ↔ e.symm q ∈ b.cut :=
  ⟨by rintro ⟨_, hp, rfl⟩; rwa [Equiv.symm_apply_apply],
    fun hp => ⟨_, hp, e.apply_symm_apply _⟩⟩

lemma box_g : (b.box e).c.g = Coord.pullback e.symm b.c.g := by
  funext q
  simp only [box, Cap.pull, Pi.one_apply, one_pow, one_smul]

lemma box_Ω : (b.box e).c.Ω = b.c.Ω ∘ e.symm := by
  funext q
  simp only [box, Cap.pull, Pi.one_apply, one_mul, Function.comp_apply]

lemma box_Ω' : (b.box e).c.Ω q = b.c.Ω (e.symm q) := congrFun box_Ω q

lemma box_phys : (b.box e).c.physical = Coord.pullback e.symm b.c.physical :=
  funext fun _ => Cap.pull_physical _ _ (h := 1) one_ne_zero

structure Setup (b : Region) (d : Data) (e : V 4 ≃ V 4) : Prop
    extends b.Gird d, b.Schedule e

namespace Setup

variable (s : b.Setup d e)
include s

lemma tendsto_inv (q : V 4) : Tendsto e.symm (𝓝 q) (𝓝 (e.symm q)) :=
  s.cdi.continuous.continuousAt

lemma diff (p : V 4) : DifferentiableAt ℝ (⇑e) p := s.cd.differentiable (by decide) p

lemma diffi (q : V 4) : DifferentiableAt ℝ (⇑e.symm) q :=
  s.cdi.differentiable (by decide) q

lemma jac (q : V 4) : jacmat e (e.symm q) * jacmat e.symm q = 1 := by
  rw [← jacmat_comp (s.diff _) (s.diffi _), Equiv.self_comp_symm, jacmat_id]

lemma det (q : V 4) : (jacmat e.symm q).det ≠ 0 := by
  have h := congrArg Matrix.det (s.jac q)
  rw [det_mul, det_one] at h
  exact right_ne_zero_of_mul (h.symm ▸ one_ne_zero)

lemma spatial_inv (q : V 4) : sp (e.symm q) = sp q := by
  rw [← s.spatial (e.symm q), Equiv.apply_symm_apply]

lemma sliced_box (hq : q ∈ (b.box e).K) : Sliced ((b.box e).c.g q) := by
  have hp := box_mem.mp hq
  have sl := s.sliced hp.1
  have t := s.temporal hp
  rw [box_g, Coord.pullback]
  refine ⟨sl.toLorentz.pull (s.det q), ?_⟩
  have n : bil (b.c.g (e.symm q))⁻¹ _ _ < 0 := sl.good.temporal_bil_neg t
  rw [← df_proj (s.diff _), ← bil_inv_pull _ (s.det q),
    mulVec_mulVec, ← transpose_mul, s.jac, transpose_one, one_mulVec, dt, bil_single] at n
  exact n

lemma grad_push (cf : ContDiffAt ℝ ∞ f (e.symm q)) :
    jacmat e.symm q *ᵥ Coord.gradUp (b.box e).c.g (f ∘ e.symm) q =
    Coord.gradUp b.c.g f (e.symm q) := by
  rw [box_g]
  change _ *ᵥ _ *ᵥ df (f ∘ e.symm) q = _
  rw [df_comp (cf.differentiableAt (by decide)) (s.diffi _),
    Coord.pullback, raise_pull _ (s.det q)]
  rfl

lemma grad_bil (cf : ContDiffAt ℝ ∞ f (e.symm q)) :
    let u := Coord.gradUp (b.box e).c.g (f ∘ e.symm) q
    let v := Coord.gradUp b.c.g f (e.symm q)
    bil ((b.box e).c.g q) u u = bil (b.c.g (e.symm q)) v v := by
  intro u v
  rw [box_g, Coord.pullback, bil_pull]
  change bil _ (_ *ᵥ Coord.gradUp _ _ _) (_ *ᵥ Coord.gradUp _ _ _) = _
  rw [s.grad_push cf]

lemma grad_time (cf : ContDiffAt ℝ ∞ f (e.symm q)) :
    Coord.gradUp (b.box e).c.g (f ∘ e.symm) q 0 =
    fderiv ℝ (fun p => e p 0) (e.symm q) (Coord.gradUp b.c.g f (e.symm q)) := by
  rw [← dot_df, ← df_proj (s.diff _), dotProduct_comm, dot_transpose_mulVec, dt,
    dotProduct_single_one, ← s.grad_push cf, mulVec_mulVec, s.jac, one_mulVec]

lemma grad_pos (hp : e.symm q ∈ b.cut) (cf : ContDiffAt ℝ ∞ f (e.symm q))
    (t : 0 < Coord.gradUp b.c.g f (e.symm q) 0)
    (n : bil (b.c.g (e.symm q)) (Coord.gradUp b.c.g f (e.symm q))
      (Coord.gradUp b.c.g f (e.symm q)) ≤ 0) :
    0 < Coord.gradUp (b.box e).c.g (f ∘ e.symm) q 0 := by
  rw [s.grad_time cf, ← dot_df]
  exact s.temporal hp _ ((s.sliced hp.1).causal_iff.mpr ⟨n, t.le⟩)
    (fun e => t.ne' (congrFun e 0))

lemma cdΩ (hp : p ∈ b.K) : ContDiffAt ℝ ∞ b.c.Ω p :=
  (s.regular hp).self_of_nhds.2.2.1

lemma scri_box (hp : e.symm q ∈ b.cut) (h : Outflow b.c b.c.Ω (e.symm q)) :
    Outflow (b.box e).c (b.box e).c.Ω q := by
  rw [box_Ω]
  have cf := s.cdΩ hp.1
  exact ⟨s.grad_pos hp cf h.1 h.2.le, (s.grad_bil cf).trans h.2⟩

/-! ### Fields and equations -/

lemma regular_box (hq : q ∈ (b.box e).K) :
    ∀ᶠ y in 𝓝 q, Sliced ((b.box e).c.g y) ∧ ContDiffAt ℝ ∞ (b.box e).c.g y ∧
      ContDiffAt ℝ ∞ (b.box e).c.Ω y ∧ ContDiffAt ℝ ∞ (b.box e).c.d y := by
  have hp := box_mem.mp hq
  have r := (s.tendsto_inv q).eventually (s.regular hp.1)
  have j (y : V 4) := (s.cdi.contDiffAt (x := y)).jacmat (r := ∞) le_rfl
  have g : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ (b.box e).c.g y := by
    rw [box_g]
    exact r.mono fun y h => (h.2.1.comp y s.cdi.contDiffAt).pull (j y)
  have a : ∀ᶠ y in 𝓝 q, ((b.box e).c.g y).IsSymm := by
    rw [box_g]; exact r.mono fun y h => h.1.isSymm.pull _
  have sl := g.self_of_nhds.continuousAt.tendsto.eventually_sliced (s.sliced_box hq) a
  filter_upwards [r, g, sl] with y h cy sy
  refine ⟨sy, cy, ?_, ?_⟩
  · rw [box_Ω]
    exact h.2.2.1.comp y s.cdi.contDiffAt
  · exact (contDiffAt_const (c := (1:ℝ))).smul
      (Cap.cd_pull4 (h.2.2.2.comp y s.cdi.contDiffAt) (j y))

lemma vacuum_box [CurvatureAPI] (hq : q ∈ (b.box e).K)
    (eqs : ∀ᶠ p in 𝓝 (e.symm q), p ∈ closure {y | b.c.Ω y ≠ 0} ∧
      (b.c.Ω p ≠ 0 → b.Solves p)) :
    ∀ᶠ y in 𝓝 q, (b.box e).c.Vacuum ∞ y := by
  have hp := box_mem.mp hq
  have v : ∀ᶠ p in 𝓝 (e.symm q), b.c.Vacuum ∞ p := by
    filter_upwards [s.regular hp.1, (s.eventually_sliced hp.1).eventually_nhds,
      eqs.eventually_nhds] with p r sl w
    exact ⟨⟨r.2.1, r.2.2.1, r.2.2.2, sl, w.mono fun _ a => a.1,
      w.mono fun _ a n => (a.2 n).2⟩, w.mono fun _ a n => (a.2 n).1⟩
  filter_upwards [(s.tendsto_inv q).eventually v, s.regular_box hq] with y u r
  exact u.pull (by decide) s.cdi.contDiffAt (s.det y)
    contDiffAt_const one_ne_zero r.1

/-! ### Shape, bottom -/

variable [Static.API]

lemma compact_box : IsCompact (b.box e).K :=
  s.cut_compact.image s.cd.continuous

omit [Static.API] in
lemma time_pos_box (hp : e.symm q ∈ b.cut) (tp : 0 < e.symm q 0) : 0 < q 0 :=
  e.apply_symm_apply q ▸ ((s.sign hp).self_of_nhds.2.mpr (s.gap_pos hp.1 tp))

lemma shape_box {P : V 4 → Prop} (hp : e.symm q ∈ b.cut)
    (h : ∀ᶠ p in 𝓝 (e.symm q), p ∈ b.K ↔ 0 ≤ b.s p ∧ P p) :
    ∀ᶠ y in 𝓝 q, y ∈ (b.box e).K ↔ 0 ≤ y 0 ∧ P (e.symm y) := by
  filter_upwards [(s.tendsto_inv q).eventually (h.and (s.sign hp))] with y ⟨w, z, _⟩
  rw [e.apply_symm_apply] at z
  rw [box_mem, s.mem_cut, w, z]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (s.gap_le_s _), h.2⟩, h.1⟩⟩

lemma bottom_box : tx 0 x ∈ (b.box e).K ↔ rad x ≤ 10 * b.R := by
  constructor
  · intro h
    have r := s.cut_radius (box_mem.mp h)
    rwa [ρ, s.spatial_inv, sp_tx] at r
  · intro r
    obtain ⟨p, hp, eq⟩ := s.lower_point r
    exact ⟨p, hp, (s.fixes hp (congrFun eq 0)).eq_of_nhds.trans eq⟩

omit [Static.API] in
lemma fixes_bottom (h : tx 0 x ∈ (b.box e).K) :
    (⇑e) =ᶠ[𝓝 (e.symm (tx 0 x))] b.lower := by
  have hp := box_mem.mp h
  apply s.fixes hp
  apply le_antisymm _ (s.mem_cut.mp hp).2
  have t := (s.sign hp).self_of_nhds.2
  rw [Equiv.apply_symm_apply, tx_zero] at t
  exact le_of_not_gt (t.not.mp (lt_irrefl _))

omit [Static.API] in
lemma inner_box [SecondAPI] (h : tx 0 x ∈ (b.box e).K) (r : rad x ≤ b.R) :
    ∀ᶠ y in 𝓝 x, (b.box e).c.Ω (tx 0 y) = 1 ∧
      Coord.sliceData (b.box e).c.physical 0 y = d y := by
  have rp : ρ (e.symm (tx 0 x)) ≤ b.R := by rwa [ρ, s.spatial_inv, sp_tx]
  have ee : (⇑e.symm) =ᶠ[𝓝 (tx 0 x)] b.atHeight := by
    filter_upwards [(s.tendsto_inv _).eventually
      ((s.lower_inner rp).and (s.fixes_bottom h))] with q ⟨a, c⟩
    rw [← c, Equiv.apply_symm_apply] at a
    exact a.symm
  have t : Continuous (tx 0 : V 3 → V 4) := continuous_const.tx continuous_id
  filter_upwards [t.continuousAt.eventually ee.eventuallyEq_nhds, s.inner r]
    with y ey dy
  constructor
  · rw [box_Ω', ey.eq_of_nhds, atHeight, sp_tx, tx_zero, zero_div, zero_add]
    exact dy.1
  · rw [box_phys]
    refine (Coord.sliceData_congr ?_).trans dy.2
    filter_upwards [ey.eventuallyEq_nhds] with z ez
    rw [Coord.pullback, Coord.pullback, ez.eq_of_nhds, ez.jacmat_eq]

lemma aligned_box : Aligned 1 b.R (b.box e).c := by
  intro x r r'
  have m := s.bottom_box.mpr r'
  have hp := box_mem.mp m
  have rp : b.R ≤ ρ (e.symm (tx 0 x)) := by rwa [ρ, s.spatial_inv, sp_tx]
  have w := s.match_far hp.1 rp
  filter_upwards [(s.tendsto_inv _).eventually
    (w.1.and (w.2.and (s.fixes_bottom m).eventuallyEq_nhds))]
    with y ⟨g, o, f⟩
  constructor
  · rw [box_g, Coord.pullback, g, Coord.pullback, ← f.eq_of_nhds, ← f.jacmat_eq,
      Equiv.apply_symm_apply, ← pull_mul, s.jac, pull_one]
  · rw [box_Ω', o, Function.comp_apply, ← f.eq_of_nhds, Equiv.apply_symm_apply]

lemma outer_box [SecondAPI] (h : tx 0 x ∈ (b.box e).K) (r : b.R ≤ rad x) :
    ∀ᶠ y in 𝓝 x, (b.box e).c.Ω (tx 0 y) = (edge 1 b.R).Ω (tx 0 y) ∧
      ((b.box e).c.Ω (tx 0 y) ≠ 0 →
        Coord.sliceData (b.box e).c.physical 0 y =
          Coord.sliceData (edge 1 b.R).physical 0 y) := by
  have t : Continuous (tx 0 : V 3 → V 4) := continuous_const.tx continuous_id
  filter_upwards [t.continuousAt.eventually
    (s.aligned_box r (s.bottom_box.mp h)).eventually_nhds] with y ey
  exact ⟨ey.self_of_nhds.2, fun _ => Coord.sliceData_congr
    (Cap.physical_congr (ey.mono fun _ a => a.1) (ey.mono fun _ a => a.2))⟩

/-! ## The two cases -/

lemma future_shape (h : b.Top d) : (b.box e).TopShape where
  compact := s.compact_box
  local_iff hq := by
    have hp := box_mem.mp hq
    rw [box_Ω]
    exact s.shape_box (P := fun p => 0 ≤ b.c.Ω p ∧ 0 ≤ b.w p) hp (h.shape hp.1)
  scri hq z := by
    have hp := box_mem.mp hq
    rw [box_Ω'] at z
    exact s.scri_box hp (h.scri hp.1 z)
  smooth hq :=
    ((s.tendsto_inv _).eventually (h.smooth (box_mem.mp hq).1)).mono fun y a =>
      a.comp y s.cdi.contDiffAt
  top hq z := by
    have hp := box_mem.mp hq
    obtain ⟨t, w, n⟩ := h.top hp.1 z
    have cw := (h.smooth hp.1).self_of_nhds
    exact ⟨s.time_pos_box hp t, s.grad_pos hp cw w n.le, (s.grad_bil cw).trans_lt n⟩
  bottom := s.bottom_box

lemma future [CurvatureAPI] [SecondAPI] (h : b.Top d) : (b.box e).Future d := by
  refine ⟨?_, s.aligned_box, s.future_shape h⟩
  exact {
    vacuum := fun hq => s.vacuum_box hq (h.equations (box_mem.mp hq).1)
    mass := zero_le_one
    radius := (mul_one _).trans_lt h.radius
    inner := s.inner_box
    outer := s.outer_box
  }

lemma vertex_cone (h : b.Cone d) :
    ∀ᶠ q in 𝓝 (e b.v), q ∈ (b.box e).K ↔ 0 ≤ (b.box e).c.Ω q ∧
      0 ≤ Coord.gradUp (b.box e).c.g (b.box e).c.Ω q 0 := by
  have g := s.gap_pos h.vertex h.vertex_box
  have gep := s.cd_gap.continuous.continuousAt.eventually (lt_mem_nhds g)
  have t := s.tendsto_inv (e b.v)
  rw [e.symm_apply_apply] at t
  obtain ⟨a, ap, aff⟩ := s.late_vertex g
  filter_upwards [t.eventually (gep.and (h.cone_iff.and (aff.and (s.regular h.vertex))))]
    with q ⟨y, co, f, r⟩
  rw [box_mem, s.mem_cut, and_iff_left y.le, co, box_Ω, Function.comp_apply,
    s.grad_time r.2.2.1, f, mul_nonneg_iff_of_pos_left ap]

omit [Static.API] in
lemma vertex_crit (h : b.Cone d) :
    fderiv ℝ (b.box e).c.Ω (e b.v) = 0 ∧
    ∃ a : ℝ, a < 0 ∧
      Coord.hessian (b.box e).c.g (b.box e).c.Ω (e b.v) =
        a • (b.box e).c.g (e b.v) := by
  obtain ⟨a, an, ha⟩ := h.hess
  have cf : ContDiffAt ℝ ∞ b.c.Ω (e.symm (e b.v)) := by
    rw [Equiv.symm_apply_apply]
    exact s.cdΩ h.vertex
  have z : fderiv ℝ b.c.Ω (e.symm (e b.v)) = 0 := by
    rw [Equiv.symm_apply_apply, h.crit]
  rw [box_Ω]
  refine ⟨crit_comp cf s.cdi.contDiffAt z, a, an, ?_⟩
  rw [hess_crit_comp cf s.cdi.contDiffAt z _ b.c.g, box_g, Coord.pullback,
    Equiv.symm_apply_apply, ha, smul_pull]

lemma past_shape (h : b.Cone d) : PastShape (b.box e).c (b.box e).K (e b.v) where
  compact := s.compact_box
  local_iff hq n := by
    have hp := box_mem.mp hq
    rw [box_Ω]
    exact s.shape_box (P := fun p => 0 ≤ b.c.Ω p) hp
      (h.shape hp.1 (e.symm_apply_eq.not.mpr n))
  scri hq n z := by
    have hp := box_mem.mp hq
    rw [box_Ω'] at z
    exact s.scri_box hp (h.scri hp.1 (e.symm_apply_eq.not.mpr n) z)
  vertex := ⟨_, s.toGird.keeps h.vertex h.vertex_box.le, rfl⟩
  time_pos := (s.sign (s.toGird.keeps h.vertex h.vertex_box.le)).self_of_nhds.2.mpr
    (s.gap_pos h.vertex h.vertex_box)
  Ω_zero := by rw [box_Ω', Equiv.symm_apply_apply, h.Ω_zero]
  crit := (s.vertex_crit h).1
  hess := (s.vertex_crit h).2
  cone_iff := s.vertex_cone h

omit [Static.API] in
lemma vacuum_core [CurvatureAPI] (h : b.Cone d)
    (hq : q ∈ interior (b.box e).K) (hqΩ : 0 < (b.box e).c.Ω q) :
    (b.box e).c.Vacuum ∞ q := by
  have hp := box_mem.mp (interior_subset hq)
  rw [box_Ω'] at hqΩ
  have i : e.symm q ∈ interior b.K := by
    have t := s.cd.continuous.continuousAt (x := e.symm q)
    rw [ContinuousAt, Equiv.apply_symm_apply] at t
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [t.eventually (mem_interior_iff_mem_nhds.mp hq)] with p m
    have w := box_mem.mp m
    rw [Equiv.symm_apply_apply] at w
    exact w.1
  refine (s.vacuum_box (interior_subset hq) ?_).self_of_nhds
  filter_upwards [isOpen_interior.mem_nhds i,
    (s.cdΩ hp.1).continuousAt.eventually (lt_mem_nhds hqΩ)] with p m o
  exact ⟨subset_closure o.ne', fun _ => h.equations m o⟩

end Setup

variable [Static.API] [CurvatureAPI] [SecondAPI]

lemma past (s : b.Setup (reverse d) e) (h : b.Cone (reverse d)) :
    (b.box e).ClosedPast d where
  toPastShape := s.past_shape h
  regular := s.regular_box
  equations hq z :=
    let v := s.vacuum_core h hq z
    ⟨v.ricci.self_of_nhds z.ne', v.divided.self_of_nhds z.ne'⟩
  radius := h.radius
  bottom := s.bottom_box
  aligned := s.aligned_box
  inner := s.inner_box

end Region

public theorem assemble [Static.API] [CurvatureAPI] [SecondAPI] : Theory where
  cone h := by
    obtain ⟨e, t⟩ := h.gird.schedule
    exact ⟨e, t.toPacking, Region.past ⟨h.gird, t⟩ h⟩
  top h := by
    obtain ⟨e, t⟩ := h.gird.schedule
    exact ⟨e, t.toPacking, Region.Setup.future ⟨h.gird, t⟩ h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Long.assemble

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long
