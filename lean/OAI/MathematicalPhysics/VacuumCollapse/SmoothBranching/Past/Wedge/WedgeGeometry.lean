module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Radial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Stationary exterior wedge geometry

Provider of `Wedge.Chart`. Inversions involving the tortoise
radius, radial relabeling of the static chart, and transfer of
metric properties. Construction of the Cartesian chart and
verification of temporality and of the componentwise Minkowski
limit at finite Scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped RealArith
open _root_.Set _root_.Filter Topology Static.Raw
open Static (SmoothMass z)
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {m : ℝ}

/-! ## Inversion of retarded time -/

namespace Prv

/-- Tortoise radius at one. -/
def unitStar (v : ℝ) := 1 + v * Real.log (1-v) + entropy v

lemma unit_bounds {v : ℝ} (hv : Tiny v) :
    1 ≤ unitStar v ∧ unitStar v ≤ 1 + √v := by
  unfold unitStar
  constructor
  · rcases hv.1.eq_or_lt with hz|hp
    · simp [← hz, entropy_zero]
    have hh := Real.log_le_log hp (show v ≤ 1 - v by rarith [hv.2])
    unfold entropy
    rarith [hp * hh]
  · have hh : Real.log (1-v) ≤ 0 :=
      Real.log_nonpos hv.one_sub_pos.le (by rarith [hv.1])
    rarith [hv.1 * hh, entropy_sqrt hv.1]

lemma unit_upper {v : ℝ} (hv : Tiny v) : unitStar v ≤ 101/100 := by
  have hx : √v ≤ 1/100 := (Real.sqrt_le_left (by rarith)).mpr (by rarith [hv.2])
  rarith [(unit_bounds hv).2, hx]

variable {d : ℝ}

lemma star_unit (hd : 0 < d) {v : ℝ} (hv : Tiny v) (h : d * v = 2*m) :
    star m d = d * unitStar v := by
  simpa only [unitStar, mul_one] using star_normalize hd.ne' h hv.one_sub_pos.ne'

lemma star_bounds (hm : 0 ≤ m) (hb : base m ≤ d) :
    d ≤ star m d ∧ star m d ≤ 101/100 * d := by
  rcases hm.eq_or_lt with h|hm
  · rw [← h, star_flat]
    exact ⟨le_rfl, by rarith [hb, base_nonneg h.le]⟩
  have hf := (base_lower hm.le).trans hb
  have hd : 0 < d := by rarith [hm, hf]
  have hv : Tiny (2*m / d) :=
    ⟨div_nonneg (by rarith [hm]) hd.le, (div_le_iff₀ hd).mpr (by rarith [hf])⟩
  rw [star_unit hd hv (mul_div_cancel₀ _ hd.ne')]
  exact ⟨by rarith [hd * (unit_bounds hv).1], by rarith [hd * unit_upper hv]⟩

def U (m d : ℝ) := -2 * star m d

lemma U_lower (hm : 0 ≤ m) (hb : base m < d) :
    -(U m d) ∈ Ioo d (3 * d) := by
  have hd := (base_nonneg hm).trans_lt hb
  unfold U
  constructor <;> rarith [star_bounds hm hb.le, hd]

lemma base_gt (hm : 0 < m) : 2*m < base m := by rarith [hm, base_lower hm.le]

lemma gt_of_base (hm : 0 ≤ m) (hb : base m < d) : 2*m < d := by
  rarith [hm, hb, base_lower hm]

lemma U_anti (hm : 0 ≤ m) : StrictAntiOn (U m) (Ici (base m)) := by
  intro x hx y hy hxy
  unfold U
  rcases hm.eq_or_lt with h|hm
  · rw [← h, star_flat, star_flat]; rarith [hxy]
  have he := star_mono hm.le ((base_gt hm).trans_le hx) ((base_gt hm).trans_le hy) hxy
  rarith [he]

lemma U_cont (hm : 0 ≤ m) : ContinuousOn (U m) (Ici (base m)) := by
  rcases hm.eq_or_lt with h|hm
  · intro x _
    unfold U
    simp only [← h, star_flat]
    exact continuousWithinAt_const.mul continuousWithinAt_id
  intro x hx
  exact (continuousAt_const.mul
    (good_of_gt hm.le ((base_gt hm).trans_le hx)).d_star.continuousAt).continuousWithinAt

lemma Dof_U (hm : 0 ≤ m) (hd : 2*m < d) : Dof m (U m d) = d := by
  have he : 2*m < Dof m (U m d) ∧ U m (Dof m (U m d)) = U m d :=
    Classical.epsilon_spec (show ∃ x, 2*m < x ∧ U m x = U m d from ⟨d, hd, rfl⟩)
  apply (star_mono hm).injOn he.1 hd
  exact mul_left_cancel₀ (show (-2:ℝ) ≠ 0 by rarith) he.2

lemma U_cd (hm : 0 ≤ m) (hd : 2*m < d) : ContDiffAt ℝ ∞ (U m) d :=
  contDiffAt_const.mul ((Static.SmoothMass.fixed (m := m) contDiffAt_id).star_op
    (good_of_gt hm hd).star_ne).cd

lemma d_U (hm : 0 ≤ m) (hd : 2*m < d) :
    HasDerivAt (U m) (-2 * (H m d)⁻¹) d :=
  (good_of_gt hm hd).d_star.const_mul _

lemma cd_Dof_U (hm : 0 ≤ m) (hd : 2*m < d) :
    ContDiffAt ℝ ∞ (Dof m) (U m d) := by
  have h := U_cd hm hd
  have hn : -2 * (H m d)⁻¹ ≠ 0 := by simp [(good_of_gt hm hd).pos.ne']
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hn)
  have he : HasFDerivAt (U m) (e : ℝ →L[ℝ] ℝ) d := (d_U hm hd).hasFDerivAt
  exact (h.to_localInverse he (by decide)).congr_of_eventuallyEq
    ((h.hasStrictFDerivAt' he (by decide)).localInverse_unique
      ((lt_mem_nhds hd).mono (fun _ h => Dof_U hm h)))

end Prv
open Prv

variable {a : ℝ}

lemma make_cut_nonpos (hm : 0 ≤ m) : cut m ≤ 0 := by
  rw [cut]
  rarith [base_nonneg hm, star_bounds hm (le_refl (base m))]

/-- Admissible retarded time. -/
def Early (m a : ℝ) : Prop := 0 ≤ m ∧ a < cut m

namespace Early

lemma eventually (ha : Early m a) : ∀ᶠ x in 𝓝 a, Early m x :=
  (gt_mem_nhds ha.2).mono fun _ h => ⟨ha.1, h⟩

lemma spec (ha : Early m a) : base m < Dof m a ∧ U m (Dof m a) = a := by
  obtain ⟨b, hb⟩ := exists_gt (max (base m) (-a))
  obtain ⟨hb, hb'⟩ := max_lt_iff.mp hb
  have h : U m b < a := by rarith [(U_lower ha.1 hb).1, hb']
  obtain ⟨d, hd, he⟩ := intermediate_value_Ioo' hb.le
    ((U_cont ha.1).mono Icc_subset_Ici_self) ⟨h, ha.2⟩
  rw [← he, Dof_U ha.1 (gt_of_base ha.1 hd.1)]
  exact ⟨hd.1, rfl⟩

lemma gt (ha : Early m a) : 2*m < Dof m a := gt_of_base ha.1 ha.spec.1

lemma pos (ha : Early m a) : 0 < Dof m a :=
  (base_nonneg ha.1).trans_lt ha.spec.1

lemma bound (ha : Early m a) : -a/3 < Dof m a := by
  have h := (U_lower ha.1 ha.spec.1).2
  rw [ha.spec.2] at h
  rarith [h]

lemma cd (ha : Early m a) : ContDiffAt ℝ ∞ (Dof m) a := by
  rw [← ha.spec.2]
  exact cd_Dof_U ha.1 ha.gt

lemma d_Dof (ha : Early m a) :
    HasDerivAt (Dof m) (-(H m (Dof m a) / 2)) a := by
  refine (HasDerivAt.of_local_left_inverse ha.cd.continuousAt (d_U ha.1 ha.gt)
    (by simp [(good_of_gt ha.1 ha.gt).pos.ne'])
    (ha.eventually.mono fun _ h => h.spec.2)).congr_deriv ?_
  rw [mul_inv_rev, inv_inv, inv_neg, div_eq_mul_inv, mul_neg]

variable (ha : Early m a) (y : ℝ) {θ : V 3} (hθ : rad θ = 1)
include ha hθ

lemma w_D : D (w m a y θ) = Dof m a := by
  rw [D, w, sp_tx, rad_smul, hθ, abs_of_pos ha.pos, mul_one]

lemma w_End : End m (sp (w m a y θ)) :=
  ⟨ha.1, ha.spec.1.trans_eq (ha.w_D y hθ).symm⟩

lemma w_u : u m (w m a y θ) = a := by rw [u, ha.w_D y hθ]; exact ha.spec.2

lemma w_y : Far.y (w m a y θ) = y := by
  rw [y_eq (ha.w_End y hθ).ne_zero, ha.w_D y hθ, w, tx_zero, mul_div_cancel_left₀ _ ha.pos.ne']

lemma w_dir : dir (sp (w m a y θ)) = θ := by
  rw [w, sp_tx, dir_smul ha.pos, dir, hθ, inv_one, one_smul]

end Early

lemma mkDofFacts (ha : Early m a) : DofFacts m a where
  lower := ha.spec.1
  lower_bound := ha.bound
  pos := ha.pos
  cd := ha.cd
  star := ha.spec.2
  w_D := ha.w_D
  w_u := ha.w_u
  w_y := ha.w_y
  w_dir := ha.w_dir

lemma make_tA_mono (hm : 0 ≤ m) : StrictMonoOn (tA m) (Iio (cut m)) := by
  intro a ha b hb h
  have ha : Early m a := ⟨hm, ha⟩
  have hb : Early m b := ⟨hm, hb⟩
  exact neg_lt_neg (Real.log_lt_log hb.pos (lt_of_not_ge fun hh => (not_le_of_gt h)
    (hb.spec.2 ▸ ha.spec.2 ▸ (U_anti hm).antitoneOn ha.spec.1.le hb.spec.1.le hh)))

lemma make_tA_tendsto (hm : 0 ≤ m) : Tendsto (tA m) atBot atBot := by
  have hd : Tendsto (Dof m) atBot atTop := tendsto_atTop.mpr fun b => by
    filter_upwards [eventually_lt_atBot (cut m), eventually_le_atBot (-3*b)] with a he hl
    rarith [Early.bound (show Early m a from ⟨hm, he⟩), hl]
  exact tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp hd)

variable {ζ : V 3} {p : V 4}

namespace End
variable (hp : End m (sp p))
include hp

lemma early : Early m (u m p) := ⟨hp.1, U_anti hp.1 self_mem_Ici hp.2.le hp.2⟩

lemma D_gt : 2*m < D p := gt_of_base hp.1 hp.2

lemma H_pos : 0 < H m (D p) := (good_of_gt hp.1 hp.D_gt).pos

lemma Dof_u : Dof m (u m p) = D p := Dof_U hp.1 hp.D_gt

lemma D_cd : ContDiffAt ℝ ∞ D p :=
  (contDiffAt_rad hp.ne_zero).comp p contDiff_sp.contDiffAt

lemma u_cd : ContDiffAt ℝ ∞ (u m) p :=
  (U_cd hp.1 hp.D_gt).comp p hp.D_cd

lemma da_u (v : V 4) :
    DA p v (u m) (2 * D p / H m (D p) * (Far.dt p ⬝ᵥ v)) := by
  refine ((da_rho hp.ne_zero v).unary (d_U hp.1 hp.D_gt)).change ?_
  dsimp [D]
  rarith

end End

lemma mkRetFacts (hp : End m (sp p)) : RetFacts m p where
  cut := hp.early.2
  bound := U_lower hp.1 hp.2
  Dof_u := hp.Dof_u
  cd := hp.u_cd
  t := by rw [tA, hp.Dof_u]; rfl
  w_id := by rw [w, hp.Dof_u, D_mul_y hp.ne_zero, D, rad_smul_dir, tx_sp]
  H_pos := hp.H_pos
  d_u v := (hp.da_u v).eq

/-! ## Radial relabeling -/

namespace Ratio

def b (v : ℝ) := 2 * unitStar v - entropy v - v

/-- Normalized areal radius for the choice of horizontal label. -/
def height (v : ℝ) := v + root v (b v)

lemma eqn (v : ℝ) : ratio v = Static.isoRadius (v/2) (height v) := rfl

lemma zero : ratio 0 = 2 := by
  rw [eqn, zero_div, isoRadius_flat, height,
    show b 0 = 2 by simp [b, unitStar, entropy_zero],
    root_zero (by norm_num), zero_add]

variable {v : ℝ} (hv : Tiny v)
include hv

lemma range : RootRange v (b v) := by
  refine ⟨hv.abs_bound, ?_⟩
  unfold b
  constructor <;> rarith [(unit_bounds hv).1, unit_upper hv, hv.entropy_bounds, hv.1, hv.2]

lemma lower : 19/10 ≤ height v := by
  have h := (range hv).err.1
  rw [show root v (b v) = height v - v by simp [height]] at h
  unfold b at h
  rarith [h, hv.entropy_bounds, (unit_bounds hv).1]

lemma pos : 0 < height v := by rarith [lower hv]

lemma sub_pos : 0 < height v - v := by rarith [lower hv, hv.2]

lemma H_lower : 1/4 ≤ H (v/2) (height v) := by
  rw [H, le_sub_comm, div_le_iff₀ (pos hv)]
  rarith [lower hv, hv.2]

lemma good : GoodR (v/2) (height v) :=
  ⟨(pos hv).ne', by rarith [H_lower hv]⟩

lemma gt_one : 1 < ratio v := by
  rw [eqn, isoRadius_eq]
  have h : 1/2 ≤ √(H (v/2) (height v)) :=
    (Real.le_sqrt (by rarith) (good hv).pos.le).mpr (by rarith [H_lower hv])
  refine lt_of_lt_of_le (show (1:ℝ) < 19/10 * (3/4)^2 by rarith)
    (mul_le_mul (lower hv)
      (pow_le_pow_left₀ (by rarith) (by rarith [h]) _) (sq_nonneg _) (pos hv).le)

lemma areal_ratio : areal (v/2) (ratio v) = height v := (good hv).areal_iso

lemma height_eq :
    height v + v * Real.log (height v - v) + entropy v = 2 * unitStar v := by
  rw [height, add_sub_cancel_left, add_assoc v, (range hv).spec.2]
  unfold b
  rarith

end Ratio

lemma make_mark_flat : mark 0 = fun ζ => (2:ℝ) • ζ := by
  funext ζ
  rw [mark, mul_zero, zero_div, Ratio.zero]

def rate (m : ℝ) (ζ : V 3) := ratio (z m ζ)

namespace End

variable (hζ : End m ζ)
include hζ

lemma rate_lower : 1 < rate m ζ := Ratio.gt_one hζ.outer.tiny

lemma rate_pos : 0 < rate m ζ := zero_lt_one.trans hζ.rate_lower

lemma mark_rad : rad (mark m ζ) = rad ζ * rate m ζ := by
  change rad (rate m ζ • ζ) = _
  rw [rad_smul, abs_of_pos hζ.rate_pos, mul_comm]

lemma mark_lower : rad ζ < rad (mark m ζ) := by
  rw [hζ.mark_rad]
  rarith [hζ.rad_pos * hζ.rate_lower]

lemma mark_outer : Static.Outer m (mark m ζ) := ⟨hζ.1, hζ.outer.2.trans hζ.mark_lower⟩

lemma mark_dir : dir (mark m ζ) = dir ζ := dir_smul hζ.rate_pos ζ

lemma ret_mark : Static.ret m (mark m ζ) = U m (rad ζ) := by
  have hv := hζ.outer.tiny
  have ha : areal m (rad (mark m ζ)) = rad ζ * Ratio.height (z m ζ) := by
    rw [hζ.mark_rad, rate, ← Ratio.areal_ratio hv, ← areal_scale hζ.rad_pos.ne',
      show rad ζ * (z m ζ / 2) = m by rarith [hζ.outer.mul_z]]
  rw [Static.ret, ha, star_normalize hζ.rad_pos.ne' hζ.outer.mul_z (Ratio.sub_pos hv).ne',
    Ratio.height_eq hv, U, star_unit hζ.rad_pos hv hζ.outer.mul_z]
  rarith

lemma F_mark : Static.F m (mark m ζ) = rate m ζ := by
  have h : rad (mark m ζ) / Static.F m (mark m ζ) = rad ζ := by
    refine (star_mono hζ.1).injOn hζ.mark_outer.Fbound (gt_of_base hζ.1 hζ.2) ?_
    rw [hζ.mark_outer.starF, hζ.ret_mark, U]
    rarith
  rw [hζ.mark_rad, div_eq_iff hζ.mark_outer.F_pos.ne'] at h
  exact mul_left_cancel₀ hζ.rad_pos.ne' h.symm

lemma rate_upper : rate m ζ < 21/10 := hζ.F_mark ▸ hζ.mark_outer.F_bounds.2

lemma unmark_mark : unmark m (mark m ζ) = ζ := by
  rw [unmark, hζ.F_mark]
  exact inv_smul_smul₀ hζ.rate_pos.ne' ζ

open Static.SmoothMass

lemma rate_smooth : SmoothMass rate m ζ := by
  have hv := hζ.outer.tiny
  have hz := hζ.outer.z_smooth
  have hw := hζ.outer.w_smooth
  have hu : SmoothMass (fun m ζ => unitStar (z m ζ)) m ζ :=
    ((const 1).add (hz.mul (((const 1).sub hz).log hv.one_sub_pos.ne'))).add hw
  have hb : SmoothMass (fun m ζ => Ratio.b (z m ζ)) m ζ :=
    (((const 2).mul hu).sub hw).sub hz
  have hh : SmoothMass (fun m ζ => Ratio.height (z m ζ)) m ζ :=
    hz.add (hz.root_op hb (Ratio.range hv))
  have hd := Ratio.good hv
  have hh' := ((const 1).sub (((const 2).mul (hz.div (const 2) (by norm_num))).div hh hd.ne))
  exact hh.mul ((((const 1).add (hh'.sqrt hd.pos.ne')).div (const 2) (by norm_num)).pow _)

lemma mark_smooth : SmoothMass mark m ζ :=
  hζ.rate_smooth.smul (fixed contDiffAt_id)

end End

lemma ret_inj {x x' : V 3} (hx : Static.Outer m x) (hx' : Static.Outer m x')
    (he : Static.ret m x = Static.ret m x') (hd : dir x = dir x') : x = x' := by
  have hr : rad x = rad x' := by
    rw [← hx.iso_good.iso_areal, ← hx'.iso_good.iso_areal]
    exact congrArg _ ((star_mono hx.1).injOn hx.areal_bound hx'.areal_bound (neg_inj.mp he))
  rw [← rad_smul_dir x, hr, hd, rad_smul_dir]

lemma make_mark_unmark {x : V 3} (hx : Static.Outer m x) (he : End m (unmark m x)) :
    mark m (unmark m x) = x := by
  have hp := inv_pos.mpr hx.F_pos
  apply ret_inj he.mark_outer hx
  · rw [he.ret_mark, unmark, rad_smul, abs_of_pos hp, U, ← div_eq_inv_mul, hx.starF]
    rarith
  · rw [he.mark_dir, unmark, dir_smul hp]

lemma det_left {n : ℕ} {f g : V n → V n} {x : V n}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) (h : g ∘ f =ᶠ[𝓝 x] id) :
    (jacmat f x).det ≠ 0 := by
  have he := congrArg Matrix.det h.jacmat_eq
  intro hh
  rw [jacmat_comp (hg.differentiableAt (by decide)) (hf.differentiableAt (by decide)),
    Matrix.det_mul, hh, mul_zero, jacmat_id, Matrix.det_one] at he
  exact zero_ne_one he

lemma raw_rate : raw m p = rate m (sp p) • p := rfl

lemma mkMarkFacts (hζ : End m ζ) : MarkFacts m ζ where
  smooth := hζ.mark_smooth
  det := det_left (g := unmark m) hζ.mark_smooth.cd
    ((hζ.mark_outer.F_smooth.cd.inv hζ.mark_outer.F_pos.ne').fun_smul contDiffAt_id)
    (hζ.eventually.mono fun _ h => h.unmark_mark)
  outer := hζ.mark_outer
  unmark_mark := hζ.unmark_mark
  F := hζ.F_mark
  raw_bottom := by rw [Static.bottom, hζ.F_mark, raw_rate, sp_tx, ← tx_smul, mul_one]; rfl
  lower := hζ.mark_lower
  upper := by rw [hζ.mark_rad]; rarith [hζ.rad_pos, hζ.rad_pos * hζ.rate_upper]

/-! ## Transfer of the metric -/

lemma make_rawInv_cd (hp : Static.Outer m (sp p)) : ContDiffAt ℝ ∞ (rawInv m) p :=
  ((hp.F_smooth.cd.comp p contDiff_sp.contDiffAt).inv hp.F_pos.ne').fun_smul contDiffAt_id

lemma make_raw_rawInv (hp : Static.Outer m (sp p)) (he : End m (sp (rawInv m p))) :
    raw m (rawInv m p) = p := by
  rw [sp_rawInv] at he
  rw [raw_rate, sp_rawInv, ← he.F_mark, make_mark_unmark hp he, rawInv,
    smul_inv_smul₀ hp.F_pos.ne']

namespace Zone

variable (hp : Zone m p)
include hp

lemma raw_smooth : SmoothMass raw m p :=
  (Static.sp_smooth.andThen hp.1.rate_smooth).smul (.fixed contDiffAt_id)

lemma raw_zone : Static.Zone m (raw m p) := by
  refine ⟨hp.1.mark_outer, ?_⟩
  rw [raw_rate, Pi.smul_apply, smul_eq_mul]
  exact ⟨by rarith [hp.1.rate_pos * hp.2.1, hp.1.rate_upper],
    by rarith [hp.1.rate_pos * hp.2.2, hp.1.rate_upper]⟩

lemma rawInv_raw : rawInv m (raw m p) = p := by
  rw [rawInv, sp_raw, hp.1.F_mark, raw_rate, inv_smul_smul₀ hp.1.rate_pos.ne']

lemma det_raw : (jacmat (raw m) p).det ≠ 0 :=
  det_left hp.raw_smooth.cd (make_rawInv_cd hp.raw_zone.outer)
    (hp.eventually.mono fun _ h => h.rawInv_raw)

lemma y_raw : Far.y (raw m p) = Far.y p := by
  rw [Static.y_ratio hp.raw_zone.sp_ne, Static.y_ratio hp.sp_ne,
    sp_raw, hp.1.mark_rad, mul_comm (rad _), raw_rate, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hp.1.rate_pos.ne']

lemma ret_raw : Static.ret m (sp (raw m p)) = u m p := hp.1.ret_mark

lemma ang_raw : ang (raw m p) = ang p := hp.1.mark_dir

lemma raw_phys :
    Coord.pullback (raw m) (Far.phys (Static.h m)) p = Far.phys (h m) p := by
  rw [Coord.pullback, Far.phys, hp.y_raw, smul_pull]
  rfl

end Zone

lemma mkRawFacts (hp : Zone m p) : RawFacts m p where
  smooth := hp.raw_smooth
  det := hp.det_raw
  zone := hp.raw_zone
  inv_raw := hp.rawInv_raw
  y := hp.y_raw
  dir := hp.ang_raw
  ret := hp.ret_raw
  pull := hp.raw_phys

namespace Zone

variable (hp : Zone m p)
include hp

lemma L_smooth : SmoothMass L m p :=
  hp.raw_smooth.andThen hp.raw_zone.L_smooth

lemma L_pos : 0 < L m p := hp.raw_zone.L_pos

lemma H_unit : 0 < 1 - 2*m * Far.y p := hp.y_raw ▸ hp.raw_zone.H_unit

lemma f_flux : f m p = Static.flux m (raw m p) := by rw [Static.flux, hp.y_raw]; rfl

lemma f_pos : 0 < f m p := hp.f_flux ▸ hp.raw_zone.flux_pos

open Static.SmoothMass in
lemma f_smooth : SmoothMass f m p := by
  have hu := ((const 2).mul mass).mul (fixed (m := m) (Far.contDiffAt_y hp.sp_ne))
  exact ((const 1).sub (hu.div hp.L_smooth hp.L_pos.ne')).div ((const 1).sub hu) hp.H_unit.ne'

lemma L_lift : ∃ g : V 4 → ℝ, ContDiffAt ℝ ∞ g p ∧
    ∀ᶠ q in 𝓝 p, L m q = 1 + Far.y q * g q := by
  obtain ⟨g, hg, he⟩ := hp.raw_zone.L_lift
  refine ⟨_, hg.comp p hp.raw_smooth.cd, ?_⟩
  filter_upwards [hp.eventually, hp.raw_smooth.cd.continuousAt.eventually he] with q hq he
  rw [L, he, hq.y_raw]; rfl

lemma L_scri (hy : p 0 = 0) : L m p = 1 := by
  obtain ⟨_, _, he⟩ := hp.L_lift
  rw [he.self_of_nhds, Far.y_eq_zero.mpr hy, zero_mul, add_zero]

lemma f_lift : ∃ g : V 4 → ℝ, ContDiffAt ℝ ∞ g p ∧
    ∀ᶠ q in 𝓝 p, f m q = 1 + Far.y q ^ 2 * g q := by
  obtain ⟨g, hg, he⟩ := hp.L_lift
  have hd : ContDiffAt ℝ ∞ (fun q => 1 - 2*m * Far.y q) p :=
    contDiffAt_const.sub (contDiffAt_const.mul (Far.contDiffAt_y hp.sp_ne))
  refine ⟨fun q => 2*m * g q / L m q / (1 - 2*m * Far.y q),
    ((contDiffAt_const.mul hg).div hp.L_smooth.cd hp.L_pos.ne').div hd hp.H_unit.ne', ?_⟩
  filter_upwards [hp.eventually, he] with q hq e
  rw [f]
  field_simp [hq.L_pos.ne', hq.H_unit.ne']
  rarith [e * (m * Far.y q)]

lemma d_raw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g k : V 4 → E}
    (hg : ContDiffAt ℝ ∞ g (raw m p)) (he : g ∘ raw m =ᶠ[𝓝 p] k) (v : V 4) :
    fderiv ℝ g (raw m p) (fderiv ℝ (raw m) p v) = fderiv ℝ k p v := by
  rw [← he.fderiv_eq, fderiv_comp p (hg.differentiableAt (by decide))
    (hp.raw_smooth.cd.differentiableAt (by decide))]
  rfl

lemma bil_h (v w : V 4) :
    bil (h m p) v w =
      f m p * (fderiv ℝ (u m) p v * fderiv ℝ Far.y p w +
        fderiv ℝ Far.y p v * fderiv ℝ (u m) p w) +
      L m p ^ 2 * (fderiv ℝ ang p v ⬝ᵥ fderiv ℝ ang p w) := by
  have hu : ContDiffAt ℝ ∞ (Static.ret m ∘ sp) (raw m p) :=
    hp.raw_zone.outer.ret_smooth.cd.comp _ contDiff_sp.contDiffAt
  have h1 := hp.d_raw (k := u m) hu (hp.eventually.mono fun _ h => h.ret_raw)
  have h2 := hp.d_raw (k := Far.y) (Far.contDiffAt_y hp.raw_zone.sp_ne)
    (hp.eventually.mono fun _ h => h.y_raw)
  have h3 := hp.d_raw (k := ang) (Static.ang_cd hp.raw_zone.sp_ne)
    (hp.eventually.mono fun _ h => h.ang_raw)
  rw [h, pull_bil, hp.raw_zone.bil_h, hp.f_flux, h1, h1, h2, h2, h3, h3]
  rfl

end Zone

/-- DN lapse coefficient. -/
def lap (m : ℝ) (p : V 4) : ℝ := 2 * f m p / H m (D p)

namespace Zone
variable (hp : Zone m p)
include hp

lemma jac_smooth : SmoothMass (fun m => jacmat (raw m)) m p := by
  obtain ⟨g, hg, he⟩ := hp.raw_smooth.factor
  refine Static.SmoothMass.via (φ := fun t => jacmat (fun q => g (t.1, q)) t.2) ?_ ?_
  · let b := (Static.massPar m, p)
    have hc : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (fun q => g (t.1, q)) t.2) b := by
      apply ContDiffAt.fderiv (n := ∞) (f := fun (t : (ℝ × ℝ) × V 4) q => g (t.1, q))
      rotate_left
      · exact contDiffAt_snd
      · decide
      exact hg.comp (b,p) (f := fun t => (t.1.1, t.2))
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact contDiffAt_matrix.mpr fun i j =>
      contDiffAt_pi.mp (hc.clm_apply (contDiffAt_const (c := Pi.single j 1))) i
  · filter_upwards [he.eventually_nhds] with t ht
    have ht' : Tendsto (fun q => (t.1,q)) (𝓝 t.2) (𝓝 t) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have he' : (fun q => g (Static.massPar t.1,q)) =ᶠ[𝓝 t.2] raw t.1 := ht'.eventually ht
    exact he'.jacmat_eq

lemma h_smooth : SmoothMass h m p :=
  ((hp.raw_smooth.andThen hp.raw_zone.h_smooth).prodMk hp.jac_smooth).map
    (fun t => pull t.1 t.2)
    ((contDiffAt_snd.matrix_transpose.matrix_mul contDiffAt_fst).matrix_mul contDiffAt_snd)

lemma lap_pos : 0 < lap m p :=
  div_pos (mul_pos (by rarith) hp.f_pos) hp.1.H_pos

lemma radial : Radial (h m p) p (lap m p) (L m p) where
  ne := hp.sp_ne
  g_pos := hp.lap_pos
  l_pos := hp.L_pos
  form v w := by
    rw [hp.bil_h, (hp.1.da_u v).eq, (hp.1.da_u w).eq, Far.fderiv_y, Far.fderiv_y, lap, D]
    rarith

lemma grad_y : Coord.gradUp (h m) Far.y p =
    (H m (D p) / (2 * D p * f m p)) • (-p) := by
  refine hp.radial.raise_y.trans ?_
  rw [lap, D, div_mul_eq_mul_div, inv_div, mul_right_comm 2]

lemma ricci [Static.API] [CurvatureAPI] (hy : p 0 ≠ 0) :
    Coord.ricci (Far.phys (h m)) p = 0 := by
  have hy' : raw m p 0 ≠ 0 := mul_ne_zero hp.1.rate_pos.ne' hy
  have hg := hp.raw_zone.metric_phys hy'
  have he : Coord.pullback (raw m) (Far.phys (Static.h m)) =ᶠ[𝓝 p] Far.phys (h m) :=
    hp.eventually.mono fun _ h => h.raw_phys
  rw [← Coord.ricci_congr he, (hg.of_le (by decide)).ricci_pullback
    (hp.raw_smooth.cd.of_le (by decide)) hp.det_raw, Coord.pullback, hp.raw_zone.ricci_phys hy']
  simp [pull]

lemma weyl [Static.API] [CurvatureAPI] (hy : p 0 = 0) : Coord.weyl (h m) p = 0 := by
  have hy' : raw m p 0 = 0 := by simp [raw, hy]
  rw [h, (hp.raw_zone.metric.of_le (by decide)).weyl_pullback
    (hp.raw_smooth.cd.of_le (by decide)) hp.det_raw, hp.raw_zone.weyl_scri hy']
  ext
  simp [pull4, eval4]

end Zone

section Scaling
variable {c : ℝ}

lemma D_dil (hc : 0 < c) : D (Static.dil c p) = c * D p := by
  rw [D, Static.sp_dil, rad_smul, abs_of_pos hc, D]

lemma L_dil (hc : 0 < c) : L (c*m) (Static.dil c p) = L m p := by
  rw [L, raw_dil hc, Static.L_dil hc, L]

lemma f_dil (hc : 0 < c) (hn : sp p ≠ 0) : f (c*m) (Static.dil c p) = f m p := by
  rw [f, L_dil hc, Static.y_dil hc hn,
    show 2 * (c*m) * (Far.y p / c) = 2*m * Far.y p by field_simp, f]

lemma lap_dil (hc : 0 < c) (hn : sp p ≠ 0) : lap (c*m) (Static.dil c p) = lap m p := by
  rw [lap, f_dil hc hn, D_dil hc, H_scale hc.ne', lap]

lemma Zone.pull_dil (hp : Zone m p) (hc : 0 < c) :
    Coord.pullback (Static.dil c) (h (c*m)) p = h m p := by
  have h' := ((zone_dil hc).mpr hp).radial
  rw [lap_dil hc hp.sp_ne, L_dil hc] at h'
  exact hp.radial.pull_dil hc h'

end Scaling

/-! ## Incoming radial lines -/

lemma L_equal {q : V 4} (hd : D p = D q) (he : p 0 = q 0) : L m p = L m q := by
  unfold D at hd
  simp only [L, Static.L, raw, D, Static.z, sp_smul, rad_smul,
    Pi.smul_apply, hd, he]

lemma unit_vec : rad (Pi.single 0 1 : V 3) = 1 := by simp [rad]

lemma End.f_eq (hp : End m (sp p)) : f m p = c m (u m p) (Far.y p) := by
  have hd := (hp.early.w_D (Far.y p) unit_vec).trans hp.Dof_u
  have he : w m (u m p) (Far.y p) (Pi.single 0 1) 0 = p 0 := by
    rw [w, tx_zero, hp.Dof_u, D_mul_y hp.ne_zero]
  rw [c, f, f, L_equal hd he, hp.early.w_y _ unit_vec]

lemma make_c_lift (ha : Early m a) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g (a, 0) ∧
      ∀ᶠ z in 𝓝 (a, 0), c m z.1 z.2 = 1 + z.2 ^ 2 * g z := by
  let φ (z : ℝ × ℝ) := w m z.1 z.2 (Pi.single 0 1)
  have hp : Zone m (φ (a,0)) :=
    ⟨ha.w_End 0 unit_vec, by norm_num [φ, w]⟩
  obtain ⟨g, hg, he⟩ := hp.f_lift
  have hd : ContDiffAt ℝ ∞ (fun z => Dof m z.1) (a, (0:ℝ)) :=
    ha.cd.comp (a,0) (f := Prod.fst) contDiffAt_fst
  have hc : ContDiffAt ℝ ∞ φ (a,0) :=
    (hd.mul contDiffAt_snd).tx (hd.fun_smul contDiffAt_const)
  refine ⟨_, hg.comp (a,0) hc, ?_⟩
  have hev : ∀ᶠ z in 𝓝 (a, (0:ℝ)), Early m z.1 :=
    continuousAt_fst.eventually ha.eventually
  filter_upwards [hc.continuousAt.eventually he, hev] with z e hz
  rw [show Far.y (φ z) = z.2 from hz.w_y _ unit_vec] at e
  exact e

lemma make_w_deriv {θ : V 3} {y : ℝ} (ha : Early m a) (hθ : rad θ = 1)
    (hy : Dof m a * y ∈ Ioo (-(1/20)) (21/20)) :
    HasDerivAt (fun b => w m b y θ)
      (c m a y • Coord.gradUp (h m) Far.y (w m a y θ)) a := by
  have hp : Zone m (w m a y θ) := ⟨ha.w_End y hθ, hy⟩
  have hf := hp.1.f_eq
  rw [ha.w_u y hθ, ha.w_y y hθ] at hf
  have hw (b) : w m b y θ = Dof m b • tx y θ := (tx_smul ..)
  rw [hp.grad_y, ha.w_D y hθ, ← hf, smul_smul,
    show f m (w m a y θ) * (H m (Dof m a) / (2 * Dof m a * f m (w m a y θ))) =
      H m (Dof m a) / (2 * Dof m a) by field_simp [hp.f_pos.ne']]
  simp only [hw, smul_smul, ← neg_smul]
  refine (ha.d_Dof.smul_const _).congr_deriv ?_
  congr 1
  field_simp [ha.pos.ne']

lemma mkMetricFacts [Static.API] [CurvatureAPI] (hp : Zone m p) : MetricFacts m p where
  smooth := hp.h_smooth
  L_smooth := hp.L_smooth
  f_smooth := hp.f_smooth
  f_eq := hp.1.f_eq
  L_pos := hp.L_pos
  f_pos := hp.f_pos
  L_scri := hp.L_scri
  f_lift := hp.f_lift
  dn := hp.radial.dn
  N := hp.radial.N
  grad_y := hp.grad_y
  ricci hy := hp.ricci hy.ne'
  bil_h := hp.bil_h
  pull_dil := hp.pull_dil
  weyl := hp.weyl

/-! ## Outer Cartesian chart -/

def gap (m : ℝ) (p : V 4) := star m (D p) - D p

lemma s_gap :
    s m p = 1 / Far.y p - D p - (1 - χ (p 0)) * gap m p := by
  rw [s, r, u, gap]
  rarith

lemma End.gap_cd (hp : End m (sp p)) : ContDiffAt ℝ ∞ (gap m) p := by
  have ht := (Static.SmoothMass.fixed (m := m) hp.D_cd).star_op
    (good_of_gt hp.1 hp.D_gt).star_ne
  exact ht.cd.sub hp.D_cd

lemma End.gap_bounds (hp : End m (sp p)) : 0 ≤ gap m p ∧ gap m p ≤ D p / 100 := by
  have h := star_bounds hp.1 (d := D p) hp.2.le
  rw [gap]
  constructor <;> rarith [h]

lemma χ_cd : ContDiff ℝ ∞ χ := lat_cd

lemma χ_bounds (Y : ℝ) : 0 ≤ χ Y ∧ χ Y ≤ 1 :=
  ⟨lat_nonneg Y, lat_le Y⟩

/-- Smooth quotient. -/
def quot (Y : ℝ) := (1 - χ Y) / (1 - Y)

lemma quot_mul (Y : ℝ) : quot Y * (1 - Y) = 1 - χ Y := by
  by_cases hy : Y = 1
  · rw [hy, χ_one (by rarith), sub_self, mul_zero]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hy))

lemma quot_zero {Y : ℝ} (hy : 1/2 ≤ Y) : quot Y = 0 := by simp [quot, χ_one hy]

lemma quot_cd (Y : ℝ) : ContDiffAt ℝ ∞ quot Y := by
  by_cases hy : 1/2 < Y
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((lt_mem_nhds hy).mono fun _ h => quot_zero h.le)
  exact (contDiffAt_const.sub χ_cd.contDiffAt).div (contDiffAt_const.sub contDiffAt_id)
    (show 1 - Y ≠ 0 by rarith [not_lt.mp hy])

lemma quot_le (Y : ℝ) : quot Y ≤ 2 := by
  rcases lt_or_ge Y (1/2) with h|h
  · exact (div_le_iff₀ (show 0 < 1 - Y by rarith [h])).mpr (by rarith [h, χ_bounds Y])
  · rw [quot_zero h]; rarith

/-- Zone on physical side. -/
def Here (m : ℝ) (p : V 4) := Zone m p ∧ 0 < p 0

namespace Here

variable (hp : Here m p)
include hp

lemma end_ : End m (sp p) := hp.1.1

lemma D_pos : 0 < D p := hp.end_.rad_pos

lemma sp_ne : sp p ≠ 0 := hp.end_.ne_zero

lemma y_pos : 0 < Far.y p := by rw [y_eq hp.sp_ne]; exact div_pos hp.2 hp.D_pos

lemma upper : p 0 < 21/20 := hp.1.2.2

lemma y_cd : ContDiffAt ℝ ∞ Far.y p := Far.contDiffAt_y hp.sp_ne

lemma eventually : ∀ᶠ q in 𝓝 p, Here m q :=
  hp.1.eventually.and ((continuous_apply _).continuousAt.eventually (lt_mem_nhds hp.2))

lemma reciprocal : 90/100 * D p < 1 / Far.y p :=
  (lt_div_iff₀ hp.y_pos).mpr (by rarith [hp.upper, D_mul_y hp.sp_ne])

lemma r_bound : D p < r m p ∧ r m p ≤ 1 / Far.y p + 2 * D p := by
  obtain ⟨hl, hh⟩ := hp.end_.gap_bounds
  have he : r m p = 1 / Far.y p + D p + gap m p + χ (p 0) * gap m p := by
    rw [gap, r, u]; rarith
  obtain ⟨hc, hc'⟩ := χ_bounds (p 0)
  rw [he]
  exact ⟨by rarith [hp.reciprocal, hp.D_pos, hl, hl * hc],
    by rarith [hh, hp.D_pos, hl * hc']⟩

lemma r_pos : 0 < r m p := hp.D_pos.trans hp.r_bound.1

lemma y_r_bound : Far.y p * r m p < 4 := by
  rarith [hp.y_pos * hp.r_bound.2, hp.upper, D_mul_y hp.sp_ne, mul_div_cancel₀ 1 hp.y_pos.ne']

lemma gain_expr :
    gain m p = (1 / Far.y p - gap m p * quot (p 0)) / rate m (sp p) := by
  rw [gain, hp.end_.F_mark]
  rfl

lemma gain_lower : D p / 4 < gain m p := by
  rw [hp.gain_expr, lt_div_iff₀ hp.end_.rate_pos]
  obtain ⟨hl, hh⟩ := hp.end_.gap_bounds
  rarith [hp.reciprocal, hh, hl * quot_le (p 0), hp.D_pos * hp.end_.rate_upper, hp.D_pos]

lemma gain_cd : ContDiffAt ℝ ∞ (gain m) p :=
  ((contDiffAt_const.div hp.y_cd hp.y_pos.ne').sub (hp.end_.gap_cd.mul
    ((quot_cd _).comp p (contDiffAt_apply ..)))).div
      (hp.end_.mark_outer.F_smooth.cd.comp p (g := Static.F m) (f := mark m ∘ sp)
        (hp.end_.mark_smooth.cd.comp p contDiff_sp.contDiffAt))
      hp.end_.mark_outer.F_pos.ne'

lemma s_factor : s m p = (gain m p * rate m (sp p)) * (1 - p 0) := by
  rw [hp.gain_expr, div_mul_cancel₀ _ hp.end_.rate_pos.ne', sub_mul, mul_assoc (gap m p),
    quot_mul, s_gap]
  rarith [D_mul_y hp.sp_ne * (1 / Far.y p), mul_div_cancel₀ 1 hp.y_pos.ne' * D p]

lemma gain_eq : s m p = gain m p * (Static.F m (sp (raw m p)) - raw m p 0) := by
  rw [hp.s_factor, sp_raw, hp.end_.F_mark, raw_rate, Pi.smul_apply, smul_eq_mul]
  rarith

lemma s_coeff_pos : 0 < gain m p * rate m (sp p) :=
  mul_pos (by rarith [hp.D_pos, hp.gain_lower]) hp.end_.rate_pos

lemma s_nonneg : 0 ≤ s m p ↔ p 0 ≤ 1 := by
  rw [hp.s_factor, mul_nonneg_iff_of_pos_left hp.s_coeff_pos, sub_nonneg]

lemma s_zero : s m p = 0 ↔ p 0 = 1 := by
  rw [hp.s_factor, mul_eq_zero, or_iff_right hp.s_coeff_pos.ne', sub_eq_zero, eq_comm]

lemma r_cd : ContDiffAt ℝ ∞ (r m) p :=
  ((contDiffAt_const.div hp.y_cd hp.y_pos.ne').sub (hp.end_.u_cd.div_const 2)).add
    ((χ_cd.contDiffAt.comp p (contDiffAt_apply ..)).mul hp.end_.gap_cd)

lemma s_cd : ContDiffAt ℝ ∞ (s m) p := hp.r_cd.add hp.end_.u_cd

lemma cart_cd (T : ℝ) : ContDiffAt ℝ ∞ (cart m T) p :=
  (contDiffAt_const.add hp.s_cd).tx (hp.r_cd.fun_smul (Static.ang_cd hp.sp_ne))

variable (T : ℝ)

lemma cart_radius : rad (sp (cart m T p)) = r m p := by
  rw [sp_cart, rad_smul, rad_dir hp.sp_ne, mul_one, abs_of_pos hp.r_pos]

lemma cart_ang : ang (cart m T p) = ang p := by
  rw [ang, sp_cart, dir_smul hp.r_pos]
  rw [dir, rad_dir hp.sp_ne, inv_one, one_smul, ang]

lemma cart_sp_ne : sp (cart m T p) ≠ 0 :=
  rad_pos_iff.mp ((hp.cart_radius T).symm ▸ hp.r_pos)

lemma ret_cart : ret T (cart m T p) = u m p := by
  rw [ret, cart_zero, hp.cart_radius, s]
  rarith

lemma outer (hy : p 0 ≤ 1) : Outer m T (cart m T p) :=
  ⟨hp.end_.1, le_add_of_nonneg_right (hp.s_nonneg.mpr hy),
    (hp.ret_cart T).trans_lt hp.end_.early.2⟩

end Here

/-! ### Temporality -/

namespace Prv

def K : ℝ :=
  1 + |sSup ((fun t => |deriv χ t|) '' Icc (0:ℝ) 2)|

lemma K_nonneg : 0 ≤ K := add_nonneg zero_le_one (abs_nonneg _)

lemma deriv_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) : deriv χ t ≤ K := by
  have hc := isCompact_Icc (a := (0:ℝ)) (b := 2) |>.image
    (χ_cd.continuous_deriv (by decide)).abs
  exact (le_abs_self _).trans (((le_csSup hc.bddAbove ⟨t,ht,rfl⟩).trans
    (le_abs_self _)).trans (le_add_of_nonneg_left zero_le_one))

lemma K_bound (hp : End m (sp p)) : K * √(z m (sp p)) ≤ 1/100 := by
  refine le_of_sq_le_sq ?_ (by rarith)
  rw [mul_pow, Real.sq_sqrt hp.outer.tiny.1, Static.z,
    ← mul_div_assoc, div_le_iff₀ hp.rad_pos]
  have hh : 10^8 * K^2 * m < rad (sp p) := hp.2
  rarith [hh, hp.rad_pos]

end Prv

namespace Here

variable (hp : Here m p)
include hp

lemma perturb : deriv χ (p 0) * gap m p ≤ D p / 100 := by
  have hv := hp.end_.outer.tiny
  have hg : gap m p ≤ D p * √(z m (sp p)) := by
    rw [gap, star_unit hp.D_pos hv hp.end_.outer.mul_z]
    rarith [hp.D_pos * (unit_bounds hv).2]
  refine (mul_le_mul (deriv_le ⟨hp.2.le, by rarith [hp.upper]⟩) hg hp.end_.gap_bounds.1
    K_nonneg).trans ?_
  rarith [hp.D_pos * K_bound hp.end_]

def ta (m : ℝ) (p : V 4) :=
  D p + (1 - χ (p 0)) * D p * ((H m (D p))⁻¹ - 1) - deriv χ (p 0) * gap m p * p 0

def tb (m : ℝ) (p : V 4) :=
  (1 / Far.y p)^2 - deriv χ (p 0) * gap m p * D p

lemma ta_pos : 0 < ta m p := by
  have hh : H m (D p) ≤ 1 := by
    rw [H]
    exact sub_le_self _ hp.end_.outer.tiny.1
  have hu : 0 ≤ (H m (D p))⁻¹ - 1 := by
    rw [← one_div, sub_nonneg, le_div_iff₀ hp.end_.H_pos, one_mul]
    exact hh
  rw [ta]
  rarith [hp.D_pos, mul_nonneg (sub_nonneg.mpr (χ_bounds (p 0)).2) hp.D_pos.le * hu,
    hp.2 * hp.perturb, hp.D_pos * hp.upper]

lemma tb_pos : 0 < tb m p := by
  have hr : (90/100 * D p)^2 ≤ (1 / Far.y p)^2 :=
    pow_le_pow_left₀ (by rarith [hp.D_pos]) hp.reciprocal.le _
  rw [tb]
  rarith [hr, hp.D_pos * hp.perturb, hp.D_pos * hp.D_pos]

lemma da_D (v : V 4) : DA p v D (-D p * (Far.dt p ⬝ᵥ v)) :=
  da_rho hp.sp_ne v

lemma da_Y (v : V 4) :
    DA p v (fun q => q 0) (D p * (Far.dy p ⬝ᵥ v) - p 0 * (Far.dt p ⬝ᵥ v)) := by
  refine (da_zero p v).change ?_
  rw [Far.dy_dot hp.sp_ne, D, ← mul_assoc, rad_t hp.sp_ne, one_mul, add_sub_cancel_right]

lemma da_s (v : V 4) :
    DA p v (s m) (ta m p * (Far.dt p ⬝ᵥ v) - tb m p * (Far.dy p ⬝ᵥ v)) := by
  have hd := hp.da_D v
  have hr := (da_y hp.sp_ne v).recip hp.y_pos.ne'
  have hc := (hp.da_Y v).unary (χ_cd.contDiffAt.differentiableAt (by decide)).hasDerivAt
  have hg := (hd.unary (good_of_gt hp.end_.1 hp.end_.D_gt).d_star).sub hd
  rw [show s m = fun p => 1 / Far.y p - D p - (1 - χ (p 0)) * (star m (D p) - D p)
    from funext fun _ => s_gap]
  refine ((hr.sub hd).sub (((DA.const 1).sub hc).mul hg)).change ?_
  rw [ta, tb, gap, div_pow]
  rarith

/-! ### Jacobian -/

def dr (p v : V 4) : ℝ := ang p ⬝ᵥ sp v

variable {T : ℝ} {v w : V 4} (hc : DA p v (cart m T) w)
include hc

lemma ds : fderiv ℝ (s m) p v = w 0 := by
  have he := ((DA.const T).add (DA.ofCd hp.s_cd v)).unique
    (hc.chain (da_zero _ _)) (Eventually.of_forall fun _ => rfl)
  rwa [zero_add] at he

lemma dr_eq : fderiv ℝ (r m) p v = dr p w := by
  have he := (DA.ofCd hp.r_cd v).unique (hc.chain
    ((da_sp _ _).chain (da_rad (hp.cart_sp_ne T) _)))
    (hp.eventually.mono fun _ h => (h.cart_radius T).symm)
  rw [he, dr, ← hp.cart_ang T]
  rfl

lemma du : fderiv ℝ (u m) p v = w 0 - dr p w := by
  have he := (DA.ofCd hp.s_cd v).unique ((DA.ofCd hp.r_cd v).add
    (DA.ofCd hp.end_.u_cd v)) (Eventually.of_forall fun _ => rfl)
  rw [hp.ds hc, hp.dr_eq hc] at he
  rw [he, add_sub_cancel_left]

lemma dang : fderiv ℝ ang p v = fderiv ℝ ang (cart m T p) w :=
  (DA.ofCd (Static.ang_cd hp.sp_ne) v).unique
    (hc.chain (DA.ofCd (Static.ang_cd (hp.cart_sp_ne T)) w))
    (hp.eventually.mono fun _ h => (h.cart_ang T).symm)

omit hc
variable (T)

lemma det : (jacmat (cart m T) p).det ≠ 0 := by
  intro hn
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hn
  rw [jacmat_mulVec] at hz
  have hc := (DA.ofCd (hp.cart_cd T) v).change hz
  have hu := hp.du hc
  rw [Pi.zero_apply, dr, sp_zero, dotProduct_zero, sub_self, (hp.end_.da_u v).eq] at hu
  have ht := (mul_eq_zero.mp hu).resolve_left
    (div_ne_zero (mul_ne_zero (by rarith) hp.D_pos.ne') hp.end_.H_pos.ne')
  have hs := hp.ds hc
  rw [Pi.zero_apply, (hp.da_s v).eq, ht, mul_zero, zero_sub, neg_eq_zero] at hs
  have hy := (mul_eq_zero.mp hs).resolve_left hp.tb_pos.ne'
  exact hv (vanish hp.sp_ne ht hy (by rw [hp.dang hc, map_zero]))

lemma dt :
    jacmat (cart m T) p 0 = ta m p • Far.dt p - tb m p • Far.dy p := by
  ext i
  change fderiv ℝ (cart m T) p (Pi.single i 1) 0 = _
  rw [← hp.ds (DA.ofCd (hp.cart_cd T) _), (hp.da_s _).eq,
    dotProduct_single_one, dotProduct_single_one]
  rfl

lemma vertical : fderiv ℝ (s m) p vert < 0 := by
  rw [(hp.da_s vert).eq, dt_v hp.sp_ne, mul_zero, dy_v hp.sp_ne, zero_sub]
  exact neg_neg_of_pos (mul_pos hp.tb_pos (Real.exp_pos _))

end Here

/-! ### Range and inverse -/

namespace End
variable {Y S : ℝ} (hζ : End m ζ)
include hζ

lemma here (hy : Y ∈ Ioo (0:ℝ) (21/20)) : Here m (tx Y ζ) :=
  ⟨⟨by rwa [sp_tx], lt_trans (by norm_num) hy.1, hy.2⟩, hy.1⟩

lemma deriv_s (hy : Y ∈ Ioo (0:ℝ) (21/20)) :
    HasDerivAt (fun y => s m (tx y ζ)) (fderiv ℝ (s m) (tx Y ζ) vert) Y := by
  have hd := (hasDerivAt_id' Y).tx (hasDerivAt_const Y ζ)
  have he : tx 1 0 = vert := by
    ext i; cases i using Fin.cases <;> simp [vert]
  rw [he] at hd
  exact ((hζ.here hy).s_cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt Y hd

lemma s_cont : ContinuousOn (fun y => s m (tx y ζ)) (Ioo (0:ℝ) (21/20)) :=
  fun _ hy => (hζ.deriv_s hy).continuousAt.continuousWithinAt

lemma s_anti : StrictAntiOn (fun y => s m (tx y ζ)) (Ioo (0:ℝ) (21/20)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo ..) hζ.s_cont fun y hy => ?_
  rw [(hζ.deriv_s (interior_subset hy)).deriv]
  exact (hζ.here (interior_subset hy)).vertical

lemma reach (hs : 0 ≤ S) : ∃ Y, Here m (tx Y ζ) ∧ s m (tx Y ζ) = S := by
  -- pick a point high enough on this vertical
  obtain ⟨b, hb⟩ := exists_gt (max (4 * rad ζ) (S + star m (rad ζ)))
  obtain ⟨hb₁, hb₂⟩ := max_lt_iff.mp hb
  have hb : 0 < b := by rarith [hb₁, hζ.rad_pos]
  let y := rad ζ / b
  have hy : 0 < y := div_pos hζ.rad_pos hb
  have hy' : y ≤ 1/4 := (div_le_iff₀ hb).mpr (by rarith [hb₁])
  have h1 : y ≤ 1 := by rarith [hy']
  have hi : Icc y 1 ⊆ Ioo (0:ℝ) (21/20) := fun _ hx => ⟨hy.trans_le hx.1, hx.2.trans_lt (by rarith)⟩
  have hl := hζ.here (hi (left_mem_Icc.mpr h1))
  have hr := hζ.here (hi (right_mem_Icc.mpr h1))
  have hyy : 1 / Far.y (tx y ζ) = b := by
    rw [y_eq hl.sp_ne, D, sp_tx, tx_zero]
    unfold y
    field_simp [hζ.rad_pos.ne']
  have he : S ∈ Icc (s m (tx 1 ζ)) (s m (tx y ζ)) := by
    rw [hr.s_zero.mpr rfl, s_eq (p := tx y ζ) hy', hyy, u, D, sp_tx]
    exact ⟨hs, by rarith [hb₂]⟩
  obtain ⟨Y,hY,e⟩ := intermediate_value_Icc' h1 (hζ.s_cont.mono hi) he
  exact ⟨Y, hζ.here (hi hY), e⟩

end End

namespace Here

variable (hp : Here m p) (T : ℝ)
include hp

lemma sp_recover : sp p =
    Dof m (ret T (cart m T p)) • ang (cart m T p) := by
  rw [hp.ret_cart, hp.end_.Dof_u, hp.cart_ang, D, ang, rad_smul_dir]

lemma inj {p' : V 4} (hp' : Here m p') (he : cart m T p = cart m T p') : p = p' := by
  have hd : sp p = sp p' := by rw [hp.sp_recover T, hp'.sp_recover T, he]
  have hs := congrArg (fun q => q 0) he
  have hy : p 0 = p' 0 := by
    refine hp.end_.s_anti.injOn ⟨hp.2, hp.upper⟩ ⟨hp'.2, hp'.upper⟩ ?_
    rw [tx_sp, hd, tx_sp]
    exact add_left_cancel (a := T) hs
  rw [← tx_sp p, hy, hd, tx_sp]

lemma inv_cart : inv m T (cart m T p) = p := by
  let q := cart m T p
  have he : ∃ p, Zone m p ∧ 0 < p 0 ∧ cart m T p = q :=
    ⟨p, hp.1, hp.2, rfl⟩
  obtain ⟨hv, hy, hq⟩ := Classical.epsilon_spec he
  exact (hp.inj T ⟨hv, hy⟩ hq.symm).symm

lemma inv_cart_germ : inv m T ∘ cart m T =ᶠ[𝓝 p] id :=
  hp.eventually.mono fun _ h => h.inv_cart T

omit hp in
private lemma inverse_aux {f g : V 4 → V 4}
    (hf : ContDiffAt ℝ ∞ f p) (hn : (jacmat f p).det ≠ 0) (he : g ∘ f =ᶠ[𝓝 p] id) :
    ContDiffAt ℝ ∞ g (f p) ∧ f ∘ g =ᶠ[𝓝 (f p)] id := by
  let A := jacmat f p
  have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn)
  let e := (A.toLinearEquiv' hu.invertible).toContinuousLinearEquiv
  have hd : HasFDerivAt f (e : V 4 →L[ℝ] V 4) p := by
    suffices (e : V 4 →L[ℝ] V 4) = fderiv ℝ f p from
      this.symm ▸ (hf.differentiableAt (by decide)).hasFDerivAt
    exact ContinuousLinearMap.ext fun v => jacmat_mulVec f p v
  have hs := hf.hasStrictFDerivAt' hd (by decide)
  have hi := hs.localInverse_unique he
  refine ⟨(hf.to_localInverse hd (by decide)).congr_of_eventuallyEq hi, ?_⟩
  filter_upwards [hi, hs.eventually_right_inverse] with y h h' using
    (congrArg f h).trans h'

lemma inv_cd : ContDiffAt ℝ ∞ (inv m T) (cart m T p) :=
  (inverse_aux (hp.cart_cd T) (hp.det T) (hp.inv_cart_germ T)).1

lemma cart_inv : cart m T ∘ inv m T =ᶠ[𝓝 (cart m T p)] id :=
  (inverse_aux (hp.cart_cd T) (hp.det T) (hp.inv_cart_germ T)).2

end Here

lemma mkCartFacts (hp : Here m p) (T : ℝ) : CartFacts m T p where
  cd := hp.cart_cd T
  s_cd := hp.s_cd
  r_cd := hp.r_cd
  r_lower := hp.r_bound.1
  r_pos := hp.r_pos
  gain_cd := hp.gain_cd
  gain_lower := hp.gain_lower
  gain_eq := hp.gain_eq
  y_r_bound := hp.y_r_bound
  s_nonneg := hp.s_nonneg
  s_zero := hp.s_zero
  radius := hp.cart_radius T
  dir := hp.cart_ang T
  ret := hp.ret_cart T
  det := hp.det T
  inv_cart := hp.inv_cart T
  cart_inv := hp.cart_inv T
  inv_cd := hp.inv_cd T
  inv_det := det_left (hp.inv_cd T) (by rw [hp.inv_cart]; exact hp.cart_cd T) (hp.cart_inv T)
  dt := ⟨_, hp.ta_pos, _, hp.tb_pos, hp.dt T⟩
  outer := hp.outer T

variable {q : V 4} {T : ℝ}

namespace Outer

variable (hq : Outer m T q)
include hq

lemma early : Early m (ret T q) := ⟨hq.1, hq.2.2⟩

lemma rad_bound : q 0 - T < rad (sp q) := by
  have he := hq.2.2.trans_le (make_cut_nonpos hq.1)
  rw [ret] at he
  rarith [he]

lemma sp_ne : sp q ≠ 0 :=
  rad_pos_iff.mp (lt_of_le_of_lt (sub_nonneg.mpr hq.2.1) hq.rad_bound)

lemma surj : ∃ p, Here m p ∧ cart m T p = q := by
  let d := Dof m (ret T q)
  let ζ := d • dir (sp q)
  have hd : rad ζ = d := by
    rw [rad_smul, abs_of_pos hq.early.pos, rad_dir hq.sp_ne, mul_one]
  have hζ : End m ζ := ⟨hq.1, hq.early.spec.1.trans_eq hd.symm⟩
  obtain ⟨Y, hp, hs⟩ := hζ.reach (sub_nonneg.mpr hq.2.1)
  refine ⟨tx Y ζ, hp, ?_⟩
  have hu : u m (tx Y ζ) = ret T q := by
    rw [u, D, sp_tx, hd]; exact hq.early.spec.2
  have hr : r m (tx Y ζ) = rad (sp q) := by
    rw [s, hu, ret] at hs
    rarith [hs]
  have ha : dir ζ = dir (sp q) := by
    rw [dir, hd]
    exact inv_smul_smul₀ hq.early.pos.ne' _
  rw [cart, hs, hr, sp_tx, ha, rad_smul_dir, add_sub_cancel, tx_sp]

lemma spec : Here m (inv m T q) ∧ cart m T (inv m T q) = q := by
  obtain ⟨p,hp,h⟩ := hq.surj
  rw [← h, hp.inv_cart]
  exact ⟨hp, rfl⟩

lemma inv_s : s m (inv m T q) = q 0 - T := by
  have he := cart_zero m T (inv m T q)
  rw [hq.spec.2] at he
  rarith [he]

end Outer

lemma mkInvFacts (hq : Outer m T q) : InvFacts m T q where
  zone := hq.spec.1.1
  pos := hq.spec.1.2
  high := hq.spec.1.s_nonneg.mp (by rw [hq.inv_s]; exact sub_nonneg.mpr hq.2.1)
  cart_inv := hq.spec.2
  bottom he := by
    refine ⟨hq.spec.1.s_zero.mp (by rw [hq.inv_s, he, sub_self]), ?_⟩
    rw [hq.spec.1.sp_recover T, hq.spec.2, ret, he, label, ang,
      show T - rad (sp q) - T = -(rad (sp q)) by rarith]

lemma Outer.rad_norm (hq : Outer m T q) : ‖q‖ ≤ rad (sp q) + |T| := by
  have hd := rad_nonneg (sp q)
  refine (congrArg norm (tx_sp q).symm).trans_le ?_
  rw [norm_tx, Real.norm_eq_abs]
  refine max_le (abs_le.mpr ?_) ((norm_le_rad _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  constructor <;> rarith [hd, hq.rad_bound, hq.2.1, le_abs_self T, neg_le_abs T]

lemma make_tendsto_y_inv (m T : ℝ) :
    Tendsto (fun q => Far.y (inv m T q))
      (cocompact (V 4) ⊓ 𝓟 {q | Outer m T q}) (𝓝 0) := by
  let l := cocompact (V 4) ⊓ 𝓟 {q | Outer m T q}
  have hev : ∀ᶠ q in l, Outer m T q :=
    mem_inf_of_right (mem_principal_self _)
  refine tendsto_order.mpr ⟨fun ε he => hev.mono fun q hq => he.trans hq.spec.1.y_pos, ?_⟩
  intro ε he
  have hn : Tendsto norm l atTop := tendsto_norm_cocompact_atTop.mono_left inf_le_left
  filter_upwards [hev, hn.eventually (eventually_ge_atTop (4/ε + |T|))] with q hq h
  have hd : 4/ε ≤ rad (sp q) := by rarith [h, hq.rad_norm]
  rw [div_le_iff₀ he] at hd
  have hy := hq.spec.1.y_r_bound
  rw [← hq.spec.1.cart_radius T, hq.spec.2] at hy
  exact (mul_lt_mul_iff_left₀ (rad_pos_iff.mpr hq.sp_ne)).mp
    (hy.trans_le (hd.trans_eq (mul_comm _ _)))

/-! ## Metric in the Cartesian chart at finite Scri

This limit will let us match to late-time coordinates on the past
leg. Where `χ = 0`, we have
`1 / y = s - u/2 = (s+r)/2`, so the null term in the physical metric
is just `f(-ds² + dr²)`. The angular term has a relative coefficient
`(L / (yr))²` compared with Euclidean.
-/

namespace Here

variable (hp : Here m p)
include hp

lemma dy_cart {v w : V 4} (hc : DA p v (cart m T) w) (hy : p 0 < 1/4) :
    (Far.y p)⁻¹ ^ 2 * fderiv ℝ Far.y p v = -(w 0 + dr p w)/2 := by
  have he := ((DA.ofCd hp.y_cd v).recip hp.y_pos.ne').unique
    (((DA.ofCd hp.s_cd v).add (DA.ofCd hp.r_cd v)).div_const 2)
    (by
      filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds hy)] with q h
      rw [s, r_eq h.le]
      rarith)
  rw [hp.ds hc, hp.dr_eq hc] at he
  rw [inv_pow]
  rarith [he]

lemma dang_dot {v w v' w' : V 4} (hc : DA p v (cart m T) w)
    (hc' : DA p v' (cart m T) w') :
    fderiv ℝ ang p v ⬝ᵥ fderiv ℝ ang p v' =
      (r m p)⁻¹ ^ 2 * (sp w ⬝ᵥ sp w' - dr p w * dr p w') := by
  rw [hp.dang hc, hp.dang hc', d_ang (hp.cart_sp_ne T), d_ang (hp.cart_sp_ne T),
    hp.cart_ang, hp.cart_radius]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    ang_dot hp.sp_ne, dotProduct_comm (sp w) (ang p), dr]
  rarith

lemma da_inv (T : ℝ) (w : V 4) :
    DA p (fderiv ℝ (inv m T) (cart m T p) w) (cart m T) w := by
  have hi := DA.ofCd (hp.inv_cd T) w
  have hd := DA.ofCd (hp.cart_cd T) (fderiv ℝ (inv m T) (cart m T p) w)
  refine hd.change ((hi.chain ?_).unique (DA.self _ _) (hp.cart_inv T))
  rw [hp.inv_cart]; exact hd

lemma bil_ext (T : ℝ) (hy : p 0 < 1/4) (w w' : V 4) :
    bil (exterior m T (cart m T p)) w w' =
      f m p * (-(w 0 * w' 0) + dr p w * dr p w') +
      (L m p / (Far.y p * r m p)) ^ 2 * (sp w ⬝ᵥ sp w' - dr p w * dr p w') := by
  have hc := hp.da_inv T w
  have hc' := hp.da_inv T w'
  rw [exterior, pull_bil, hp.inv_cart, Far.phys, smul_bil, hp.1.bil_h, hp.du hc, hp.du hc',
    hp.dang_dot hc hc', mul_add]
  congr 1
  · rw [mul_left_comm _ (f m p), mul_add ((Far.y p)⁻¹^2),
      mul_left_comm _ (w 0 - _), hp.dy_cart hc' hy,
      ← mul_assoc ((Far.y p)⁻¹^2), hp.dy_cart hc hy]
    rarith
  · rw [div_eq_mul_inv (L m p), mul_inv_rev]
    rarith

lemma yr_small (hy : p 0 < 1/4) : Far.y p * r m p = 1 - Far.y p * (u m p / 2) := by
  rw [r_eq hy.le, mul_sub, mul_div_cancel₀ 1 hp.y_pos.ne']

end Here

lemma Zone.bil_tends (hp : Zone m p) (he : p 0 = 0) (T : ℝ) (w w' : V 4) :
    Tendsto (fun q => bil (exterior m T (cart m T q)) w w')
      (𝓝[{p | 0 < p 0}] p) (𝓝 (bil (eta 4) w w')) := by
  have hy := Far.y_eq_zero.mpr he
  let yr := fun q => 1 - Far.y q * (u m q / 2)
  have yr0 : yr p = 1 := by simp [yr,hy]
  let dd := fun q => Here.dr q w * Here.dr q w'
  let b := fun q =>
    f m q * (-(w 0 * w' 0) + dd q) +
      (L m q / yr q)^2 * (sp w ⬝ᵥ sp w' - dd q)
  have hb : b p = bil (eta 4) w w' := by
    simp [b, yr0, hp.L_scri he, bil_eta, f, hy]
  have hr : ContinuousAt yr p :=
    continuousAt_const.sub ((Far.contDiffAt_y (k := ∞) hp.sp_ne).continuousAt.mul
      (hp.1.u_cd.continuousAt.div_const 2))
  have hd : ContinuousAt dd p := by
    have ha := (Static.ang_cd hp.sp_ne).continuousAt
    exact (ha.dotProduct continuousAt_const).mul (ha.dotProduct continuousAt_const)
  have hc : ContinuousAt b p :=
    (hp.f_smooth.cd.continuousAt.mul (continuousAt_const.add hd)).add
      (((hp.L_smooth.cd.continuousAt.div hr (by rw [yr0]; exact one_ne_zero)).pow 2).mul
        (continuousAt_const.sub hd))
  rw [← hb]
  refine hc.continuousWithinAt.tendsto.congr' ?_
  have hs : ∀ᶠ q in 𝓝 p, q 0 < 1/4 := (continuous_apply _).continuousAt.eventually
    (gt_mem_nhds (show p 0 < 1/4 by rw [he]; rarith))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hp.eventually,
    mem_nhdsWithin_of_mem_nhds hs] with q hq hz hy
  have h : Here m q := ⟨hz, hq⟩
  rw [h.bil_ext T hy, h.yr_small hy]

/-! ## Assembly -/

theorem makeChart [Static.API] [CurvatureAPI] : Chart where
  cut_nonpos := make_cut_nonpos
  DofFacts hm ha := mkDofFacts ⟨hm, ha⟩
  tA_tendsto := make_tA_tendsto
  tA_strictMonoOn := make_tA_mono
  markFacts := mkMarkFacts
  mark_unmark := make_mark_unmark
  rawInv_cd := make_rawInv_cd
  raw_rawInv := make_raw_rawInv
  retFacts := mkRetFacts
  rawFacts := mkRawFacts
  metricFacts := mkMetricFacts
  cartFacts hp hy := mkCartFacts ⟨hp, hy⟩
  invFacts := mkInvFacts
  tendsto_y_inv := make_tendsto_y_inv
  c_lift hm ha := make_c_lift ⟨hm, ha⟩
  w_deriv hm ha := make_w_deriv ⟨hm, ha⟩
  mark_flat := make_mark_flat
  exterior_tends hp he T := tendsto_matrix.mpr fun i j => by
    simpa only [bil_single] using hp.bil_tends he T (Pi.single i 1) (Pi.single j 1)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Past.Wedge.makeChart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge
