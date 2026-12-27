module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
public import OAI.NumberTheory.BirchSwinnertonDyer.Compact


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable [P.Saturated]

namespace Ban

open Real

variable {X Y : Ban 𝕜 P}

omit [P.Saturated] in
theorem isIso_scalar (X : Ban 𝕜 P) {a : 𝕜} (ha : a ≠ 0) : IsIso (X.scalar a) :=
  X.scalar.isIso (isUnit_iff_ne_zero.mpr ha)

omit [P.Saturated] in
theorem isIso_exp (X : Ban 𝕜 P) (t : ℝ) : IsIso (X.scalar (exp t)) :=
  X.isIso_scalar (by exact_mod_cast (exp_pos t).ne')

namespace Finite

theorem finiteVol (hX : X.Finite) {r : ℝ} (hr : 0 < r) :
    FiniteVol (X.ball r) :=
  hX.isLC.finiteVol hr

theorem ball_norm (hX : X.Finite) : volAt X.ballOrigin (X.ball 1) = 0 :=
  zero_volAt _ (hX.finiteVol zero_lt_one)

theorem vol_ball_norm (hX : X.Finite) {a : 𝕜} (ha : a ≠ 0) :
    volAt X.ballOrigin (X.ball ‖a‖) = ↑(logDet (X.scalar a)) := by
  have := X.isIso_scalar ha
  have e : (X.ball 1).image (X.scalar a) = X.ball ‖a‖ := by
    simpa only [mul_one] using X.gauge.image_ball_scalar a 1
  rw [← e, hX.lc.volAt_image _ X.ballOrigin, hX.ball_norm, zero_add,
    add_sub_cancel_right]

private def chi (hX : X.Finite) : ℝ →+ ℝ where
  toFun t := logDet (X.scalar (exp t))
  map_zero' := by simp [hX.lc.logDet_id]
  map_add' s t := by
    have := X.isIso_exp s
    have := X.isIso_exp t
    rw [exp_add, RCLike.ofReal_mul, X.scalar.mul, hX.lc.logDet_comp, add_comm]

private theorem vol_exp (hX : X.Finite) (t : ℝ) :
    volAt X.ballOrigin (X.ball (exp t)) = ↑(chi hX t) := by
  have h := hX.vol_ball_norm (a := exp t) (by exact_mod_cast (exp_pos t).ne')
  rw [RCLike.norm_ofReal, abs_of_pos (exp_pos _)] at h
  exact h

private theorem pad (hX : X.Finite) {t : ℝ} (ht : 0 ≤ t) :
    chi hX t ≤ (ocost (𝟙 X) (-t)).toReal ∧
      (ocost (𝟙 X) (-t)).toReal ≤ chi hX t + chi hX (log 2) := by
  have hc : (h (X.ball 1) (X.ball (exp (-t))) : EReal) =
      ↑(ocost (𝟙 X) (-t)).toReal := by
    rw [EReal.coe_ennreal_toReal (ocost_ne_top hX _ _), ocost_eq]
    simp
  constructor
  · have h := volAt_le (A := X.ball 1) X.ballOrigin
      (.inl (hX.finiteVol (exp_pos (-t))).ne_bot)
    rw [hX.ball_norm, hc, vol_exp hX, map_neg, ← EReal.coe_add, EReal.coe_nonneg] at h
    linarith
  · have hb : X.ball 1 - X.ball (exp (-t)) ≤ X.ball (exp (log 2)) := by
      rw [exp_log (by norm_num), sub_eq_add_neg]
      simp only [ball,Balls.neg_ball]
      exact (X.gauge.add_ball zero_le_one (exp_pos _).le).trans
        (X.gauge.ball_mono (by linarith [show exp (-t) ≤ 1 by simpa]))
    have h := (hX.lc.pad_sub_volAt X.ballOrigin _ _).trans (volAt_mono _ hb)
    rw [hc, vol_exp hX, vol_exp hX, map_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    linarith

private theorem slope (hX : X.Finite) :
    Tendsto (fun t => chi hX t / t) atTop (𝓝 X.dim) := by
  have hi := ocost_limit_toReal (rk_ne_top hX (𝟙 X))
  rw [rk_id,toReal_rank] at hi
  have lo := hi.sub (tendsto_const_nhds.div_atTop (a := chi hX (log 2)) tendsto_id)
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [id_eq, ← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (pad hX ht.le).2) ht.le
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_le_div_of_nonneg_right (pad hX ht.le).1 ht.le

theorem logDet_exp (hX : X.Finite) (t : ℝ) :
    logDet (X.scalar (exp t)) = X.dim * t := by
  change chi hX t = _
  have pos (t : ℝ) (ht : 0 < t) : chi hX t = X.dim * t := by
    have h : Tendsto (fun n : ℕ => n • t) atTop atTop := by
      simpa [nsmul_eq_mul] using tendsto_natCast_atTop_atTop.atTop_mul_const ht
    apply (div_eq_iff ht.ne').mp
    refine tendsto_nhds_unique tendsto_const_nhds (((slope hX).comp h).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
      mul_div_mul_left _ _ (by positivity)]
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · simpa using pos (-t) (neg_pos.mpr ht)
  · simp
  · exact pos t ht

theorem volAt_ball (hX : X.Finite) {r : ℝ} (hr : 0 < r) :
    volAt X.ballOrigin (X.ball r) = ↑(X.dim * log r) := by
  conv_lhs => rw [← exp_log hr, vol_exp hX]
  exact congrArg _ (hX.logDet_exp _)

theorem volR_ball (hX : X.Finite) {r : ℝ} (hr : 0 < r) :
    volR (X.ball r) = X.dim * log r - X.ballOrigin := by
  have h := hX.volAt_ball hr
  rw [(hX.finiteVol hr).volAt_eq, EReal.coe_eq_coe_iff] at h
  exact eq_sub_of_add_eq h

theorem vol_ball (hX : X.Finite) {r : ℝ} (hr : 0 < r) :
    vol (X.ball r) = ↑(X.dim * log r - X.ballOrigin) := by
  rw [← (hX.finiteVol hr).coe_volR, hX.volR_ball hr]

theorem logDet_scalar (hX : X.Finite) {a : 𝕜} (ha : a ≠ 0) :
    logDet (X.scalar a) = X.dim * log ‖a‖ :=
  EReal.coe_eq_coe_iff.mp ((hX.vol_ball_norm ha).symm.trans (hX.volAt_ball (by positivity)))

theorem vol_scalar (hX : X.Finite) {a : 𝕜} (ha : a ≠ 0) (S : X.obj.Part) :
    vol (S.image (X.scalar a)) = vol S + ↑(X.dim * log ‖a‖) := by
  have := X.isIso_scalar ha
  rw [hX.lc.vol_image, hX.logDet_scalar ha]

theorem volAt_scalar (hX : X.Finite) {a : 𝕜} (ha : a ≠ 0) (b : ℝ) (S : X.obj.Part) :
    volAt b (S.image (X.scalar a)) = volAt b S + ↑(X.dim * log ‖a‖) := by
  rw [volAt, volAt, hX.vol_scalar ha, add_right_comm]

theorem isLogDet_exp (hX : X.Finite) (t : ℝ) :
    IsLogDet (X.action (exp t)).hom (X.rank.toReal * t) := by
  change IsLogDet (X.scalar _) _
  have := X.isIso_exp t
  rw [toReal_rank, ← hX.logDet_exp]
  exact hX.lc.isLogDet _

/-- No discontinuities at positive radii in the homogeneous case. -/
theorem continuousAt_vol_ball (hX : X.Finite) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun t => vol (X.ball t)) r := by
  have h : ContinuousAt (fun t => ((X.dim * log t - X.ballOrigin : ℝ) : EReal)) r :=
    continuous_coe_real_ereal.continuousAt.comp
      ((continuousAt_const.mul (continuousAt_log hr.ne')).sub continuousAt_const)
  exact h.congr (by filter_upwards [lt_mem_nhds hr] with t ht; rw [hX.vol_ball ht])

theorem vol_ball_of_contains (hX : X.Finite) {r : ℝ} (hr : 0 < r) {S : X.obj.Part}
    (hs : S ≤ X.ball r) (h : ∀ t, 0 < t → t < r → X.ball t ≤ S) :
    vol S = vol (X.ball r) := by
  refine le_antisymm (vol_mono hs)
    (le_of_tendsto ((hX.continuousAt_vol_ball hr).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio r))) ?_)
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  exact vol_mono (h t ht.1 ht.2)

theorem isZero_of_discrete (hX : X.Finite) (hd : LCDiscrete X.obj) : IsZero X := by
  have := X.isIso_exp 1
  apply hX.dim_eq_zero_iff.mp
  simpa [hX.logDet_exp] using hd.logDet (X.scalar (exp 1))

theorem isZero_of_compact (hX : X.Finite) (hc : LCCompact X.obj) : IsZero X := by
  have := X.isIso_exp 1
  apply hX.dim_eq_zero_iff.mp
  simpa [hX.logDet_exp] using hc.logDet (X.scalar (exp 1))

end Finite

theorem discrete_iff : LCDiscrete X.obj ↔ IsZero X :=
  ⟨fun hd => (finite_iff_lc.mpr hd.lc).isZero_of_discrete hd,
    fun h => .of_isZero ((isZero_iff X).mp h)⟩

theorem compact_iff : LCCompact X.obj ↔ IsZero X :=
  ⟨fun hc => (finite_iff_lc.mpr hc.lc).isZero_of_compact hc,
    fun h => .of_isZero ((isZero_iff X).mp h)⟩

end Ban

namespace FiniteBan

open Real

variable {X Y Z : P.RAb}

theorem isZero_of_compact (hX : FiniteBan X) (hc : LCCompact X) : IsZero X :=
  (Ban.isZero_iff hX.ban).mp (Ban.compact_iff.mp hc)

theorem isZero_of_discrete (hX : FiniteBan X) (hd : LCDiscrete X) : IsZero X :=
  (Ban.isZero_iff hX.ban).mp (Ban.discrete_iff.mp hd)

theorem logDet_int (hX : FiniteBan X) (n : ℤ) (hn : n ≠ 0) :
    logDet (n • 𝟙 X) = dim X * log n := by
  have h := hX.finite_ban.logDet_scalar (a := n) (by exact_mod_cast hn)
  rw [hX.ban.scalar.intCast, Real.norm_eq_abs, Real.log_abs] at h
  exact h

theorem logDet_nat' (hX : FiniteBan X) (n : ℕ) (hn : 0 < n) :
    logDet (n • 𝟙 X) = dim X * log n := by
  simpa using hX.logDet_int n (by exact_mod_cast hn.ne')

/-- Additivity, finite case, from the scalar law and naturality
of Fubini (using scalar 2). -/
theorem dim_ses_finite (hX : FiniteBan X) (hY : FiniteBan Y) (hZ : FiniteBan Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) : dim Y = dim X + dim Z := by
  let n : ℕ := 2
  have hn : 0 < n := by decide +revert
  have := hX.isIso_nat n hn
  have := hY.isIso_nat n hn
  have := hZ.isIso_nat n hn
  have s := hY.lc.ses hZ.lc h
  have e := s.defect_naturality s (n • 𝟙 X) (n • 𝟙 Y) (n • 𝟙 Z) (by simp) (by simp)
  rw [hX.logDet_nat' n hn, hY.logDet_nat' n hn, hZ.logDet_nat' n hn] at e
  apply mul_right_cancel₀ (log_pos (show 1 < (n:ℝ) by norm_num [n])).ne'
  linarith

end FiniteBan

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
