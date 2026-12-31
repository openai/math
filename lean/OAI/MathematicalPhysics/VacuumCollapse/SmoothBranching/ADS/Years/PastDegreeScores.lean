module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPICalibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIWet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeReversal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsMeter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPINorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.TowOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFloor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICargo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice

/-!
# Bootstrap of the coarse reversal scores

Construction of the reversal scores and reading (ADS ysetup, ydegree),
specification of the inequalities they test, and continuity.

We also construct the pair from the normalized field. On the short
trajectory we show it already satisfies coarse bootstrap bounds
and arbitrary leakage bounds. This goes into the initialization of
the degree. Here a quantitative inversion argument is needed to carry
the bounds through the nonlinear change of variables.

Finally implement the floor-level estimates (see `Floor`).

Contract providers:
* `Bench`, `MeterID`, `NeedleID`, `BenchOK`, `BenchWet`.
* `Tow`, `TowOK`, `TowWet`.
* `Spring`.
* `FloorAPI`, `RestoreU`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

noncomputable section

section
open scoped Ultra.Auction

section

open Micro Ultra RM Action Front
open scoped FastInstances FastInstances.Normed

/-! ## Scores -/

section

variable [Period]

/-- Test all panes with their respective prices. -/
def test (f p : Pane → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => f i / p i)

theorem bound {f p : Pane → ℝ} (h : test f p ≤ 1) (hp : ∀ i, 0 < p i) (i) :
    f i ≤ p i :=
  (div_le_one (hp i)).mp ((Finset.sup'_le_iff ..).mp h i (Finset.mem_univ i))

theorem strict {f p : Pane → ℝ} (h : ∀ i, f i < p i) (hp : ∀ i, 0 < p i) :
    test f p < 1 :=
  (Finset.sup'_lt_iff ..).mpr fun i _ => (div_lt_one (hp i)).mpr (h i)

theorem continuous_test {α : Type*} [TopologicalSpace α] {f p : α → Pane → ℝ} {s : Set α}
    (hf : ∀ i, ContinuousOn (fun a => f a i) s)
    (hc : ∀ i, ContinuousOn (fun a => p a i) s)
    (hp : ∀ a i, 0 < p a i) :
    ContinuousOn (fun a => test (f a) (p a)) s :=
  ContinuousOn.finset_sup'_apply _ fun i _ => (hf i).div (hc i) (fun a _ => (hp a i).ne')

end

namespace ScoreImpl

variable [Request] [Design] [Moment] [Tempo] [Horizon]

public def coarseU (u : RawField) : ℝ :=
  test (fun i => wnorm 1 (Wide i u)) (fun i => priceU (mark i))

variable [KitPt]

public def envelopeX (x : RunField) : ℝ :=
  test (fun i => W (mark i) * DNorm (Wide i x)) (fun _ => N ^ eta)

public def residualY (y : RunField) : ℝ :=
  max
    (test
      (fun i => W (mark i) * DNorm (hicut medium (Wide i y)))
      (fun _ => N ^ (-eps)))
    (test
      (fun i => W (mark i) * X opPath (wavePart (hicut hard (Wide i y))))
      (fun _ => N ^ (-1.5 * eps)))

end ScoreImpl

open ScoreImpl

section Build

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Tow] [Aurora] [Kit]
  [Leak.Meter] [Soft.Needle]

/-- Reversal measurements. -/
@[expose, instance_reducible]
public def buildBench : Bench where
  uScoreAt w := letI := leg w; coarseU (rawUAt w)
  xScoreAt w := letI := leg w; envelopeX (pairXAt w)
  approxScoreAt w := letI := leg w; residualY (pairYAt w)
  leakScoreAt w := letI := leg w; Leak.score (pairXAt w)
  readingAt w := (m / M)⁻¹ • Soft.dialRead (duration w) (wavePart (pairXAt w))

attribute [local instance] buildBench

/-! ## Calibration and bounds -/

public theorem provideMeterID : MeterID where
  eq := GoodShot.course.mono fun hc => by
    change (letI := leg control; Leak.score pairX) = _
    rw [hc.leg_eq]

public theorem provideNeedleID : NeedleID where
  eq := GoodShot.course.mono fun hc => by
    rw [hc.2]
    rfl

section

variable [Voyage] [Shot] [Span] [GoodShot]

theorem eq_u : Ev (uScore = coarseU rawU) :=
  GoodShot.course.mono fun hc => by
    change (letI := leg control; coarseU rawU) = _
    rw [hc.leg_eq]

theorem eq_x : Ev (xScore = envelopeX pairX) :=
  GoodShot.course.mono fun hc => by
    change (letI := leg control; envelopeX pairX) = _
    rw [hc.leg_eq]

theorem eq_y : Ev (approxScore = residualY pairY) :=
  GoodShot.course.mono fun hc => by
    change (letI := leg control; residualY pairY) = _
    rw [hc.leg_eq]

end

public theorem provideBenchOK [Vessel] : BenchOK where
  boundU := by
    intro _ _ _ _ _ _
    filter_upwards [eq_u, Loaded.u] with _ he h
    rw [he, coarseU] at h
    exact bound h (fun i => priceU_pos _)
  boundX := by
    intro _ _ _ _ _ _
    filter_upwards [eq_x, Loaded.x] with _ he h
    rw [he, envelopeX] at h
    exact bound h (fun _ => Real.rpow_pos_of_pos N_pos _)
  boundMedium := by
    intro _ _ _ _ _ _
    filter_upwards [eq_y, Sharp.approx] with _ he h
    rw [he, residualY, max_le_iff] at h
    exact bound h.1 (fun _ => Real.rpow_pos_of_pos N_pos _)
  boundHard := by
    intro _ _ _ _ _ _
    filter_upwards [eq_y, Sharp.approx] with _ he h
    rw [he, residualY, max_le_iff] at h
    exact bound h.2 (fun _ => Real.rpow_pos_of_pos N_pos _)
  strictU h := by
    have h : Ev (∀ i : Pane, wnorm 1 (Wide i rawU) < priceU (mark i)) :=
      ev_forall'.mpr h
    filter_upwards [eq_u, h] with _ he h'
    rw [he, coarseU]
    exact strict h' (fun i => priceU_pos _)
  strictX h := by
    have h : Ev (∀ i : Pane, W (mark i) * DNorm (Wide i pairX) < N ^ eta) :=
      ev_forall'.mpr h
    filter_upwards [eq_x, h] with _ he h'
    rw [he, envelopeX]
    exact strict h' (fun _ => Real.rpow_pos_of_pos N_pos _)
  strictApprox h g := by
    have h : Ev (∀ i : Pane, W (mark i) * DNorm (hicut medium (Wide i pairY)) < N ^ (-eps)) :=
      ev_forall'.mpr h
    have g : Ev (∀ i : Pane, W (mark i) *
        X opPath (wavePart (hicut hard (Wide i pairY))) < N ^ (-1.5 * eps)) :=
      ev_forall'.mpr g
    filter_upwards [eq_y, h, g] with _ he h' g'
    rw [he, residualY, max_lt_iff]
    exact ⟨strict h' (fun _ => Real.rpow_pos_of_pos N_pos _),
      strict g' (fun _ => Real.rpow_pos_of_pos N_pos _)⟩

end Build

/-! ## Continuity -/

section

variable [Period] {α : Type} [TopologicalSpace α]

/-- Continuity of a pair, with wave measured in H¹ and elliptic in L². -/
structure Joint (x : α → RunField) (s : Set α) : Prop where
  wave : WContinuousOn (full 1) (fun a => wavePart (x a)) s
  ell : WContinuousOn 1 (fun a => ellPart (x a)) s

namespace Joint

variable {x y : α → RunField} {s : Set α}

theorem cut (h : Joint x s) (r) : Joint (fun a => hicut r (x a)) s :=
  ⟨(h.wave.map (mbd_hicut ..).maps).congr (fun _ _ => sumLeft_hicut ..),
   (h.ell.map (mbd_hicut ..).maps).congr (fun _ _ => sumRight_hicut ..)⟩

theorem sub (h : Joint x s) (g : Joint y s) : Joint (fun a => x a - y a) s :=
  ⟨(h.wave.sub g.wave).congr (fun _ _ => map_sub ..),
   (h.ell.sub g.ell).congr (fun _ _ => map_sub ..)⟩

variable [KitPt]

theorem cont_X (h : Joint x s) (hd : MMaps (full 1) 1 opPath) :
    ContinuousOn (fun a => X opPath (wavePart (x a))) s :=
  fun a ha => tendsto_Xr opPath 1 hd (h.wave a ha).2

theorem cont_D (h : Joint x s) (hd : MMaps (full 1) 1 opPath) :
    ContinuousOn (fun a => DNorm (x a)) s :=
  (h.cont_X hd).add h.ell.norm

end Joint

end

section

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Tow] [Aurora] [Kit]
  [Leak.Meter] [Soft.Needle] [Vessel]

attribute [local instance] buildBench

theorem continuity_tests [Voyage] [UIdx]
    (hr : ∀ w ∈ controlSet, letI := leg w; Room)
    (hd : MMaps (full 1) 1 opPath)
    (hu : ∀ i, WContinuousOn 1 (fun w => Wide i (rawUAt w)) wet)
    (hx : ∀ i, Joint (fun w => Wide i (pairXAt w)) wet)
    (hy : ∀ i, Joint (fun w => Wide i (pairYAt w)) wet) :
    ContinuousOn uScoreAt wet ∧ ContinuousOn xScoreAt wet ∧
      ContinuousOn approxScoreAt wet := by
  have cd (t : ℝ) : Continuous (fun w => (duration w, t)) :=
    duration_cont.prodMk continuous_const
  have cw (t : ℝ) : ContinuousOn (fun w => letI := leg w; W t) wet := by
    intro w hw
    let := leg w
    exact ((Room.W_cd (hr w hw.1) t).continuousAt.comp
      (x := w) (cd t).continuousAt).continuousWithinAt
  have cpu (t : ℝ) : ContinuousOn (fun w => letI := leg w; priceU t) wet := by
    intro w hw
    let := leg w
    exact (((Room.mu_cd (hr w hw.1) t).continuousAt.mul
      ((Room.P_cd (hr w hw.1) t).continuousAt.pow (D + 200))).comp
      (x := w) (cd t).continuousAt).continuousWithinAt
  refine ⟨?_, ?_, ?_⟩
  · change ContinuousOn (fun w => letI := leg w; coarseU (rawUAt w)) wet
    unfold coarseU
    refine continuous_test (fun i => (hu i).norm) (fun i => cpu _) ?_
    intro w i
    let := leg w
    exact priceU_pos _
  · change ContinuousOn (fun w => letI := leg w; envelopeX (pairXAt w)) wet
    unfold envelopeX
    exact continuous_test (fun i => (cw _).mul ((hx i).cont_D hd))
      (fun _ => continuousOn_const) (fun _ _ => Real.rpow_pos_of_pos N_pos _)
  · have rule {f g : Control → ℝ} (cf : ContinuousOn f wet) (cg : ContinuousOn g wet) :
        ContinuousOn (fun w => max (f w) (g w)) wet :=
      fun w hw => (cf w hw).max (cg w hw)
    change ContinuousOn (fun w => letI := leg w; residualY (pairYAt w)) wet
    unfold residualY
    apply rule
    · exact continuous_test (fun i => (cw _).mul (((hy i).cut medium).cont_D hd))
        (fun _ => continuousOn_const) (fun _ _ => Real.rpow_pos_of_pos N_pos _)
    · exact continuous_test (fun i => (cw _).mul (((hy i).cut hard).cont_X hd))
        (fun _ => continuousOn_const) (fun _ _ => Real.rpow_pos_of_pos N_pos _)

public theorem provideBenchWet [TowWet] [AuroraWet] [Leak.MeterAPI] [Soft.NeedleOK]
    [GraphAPI] [Timing] [GalaxyAPI] [SplitAPI] : BenchWet where
  cont := by
    intro voyage
    have hm : Ev (MMaps (full 1) 1 opPath) := by
      simpa only [zero_add, Lane.wt_F, SobWt.zero] using (shift_path.bound 0).maps
    filter_upwards [TowWet.u 0, TowWet.x 0, TowWet.wave 1, AuroraWet.front,
        Timing.room_all, Timing.full_ok, hm, Leak.MeterAPI.tendsto_score,
        Soft.NeedleOK.continuous] with _ hu hx hw hf hr hfull hd hleak hneedle
    rw [SobWt.zero] at hu hx
    have x : Joint pairXAt wet := ⟨hw, hx.map (mbd_sumRight 1).maps⟩
    have y : Joint pairYAt wet := x.sub
      ⟨hf.congr (fun _ _ => sumLeft_sumLeft _),
       WContinuousOn.zero.congr (fun _ _ => sumRight_sumLeft _)⟩
    have wide {f : Control → RunField} (h : Joint f wet) (i : Pane) :
        Joint (fun w => Wide i (f w)) wet :=
      ⟨(h.wave.map ((Wide_narrow i).full_maps _)).congr (fun _ _ => sumLeft_Wide ..),
       (h.ell.map (Wide_narrow i).mbd.maps).congr (fun _ _ => sumRight_Wide ..)⟩
    obtain ⟨cu, cx, cy⟩ := continuity_tests
      (fun w hw => letI := leg w; hr (duration_bounds hw hfull)) hd
      (fun i => hu.map (Wide_narrow i).mbd.maps)
      (wide x) (wide y)
    refine ⟨cu, cx, cy, ?_, ?_⟩
    · intro w hp
      let := leg w
      exact hleak (duration_bounds hp.1 hfull) duration_cont.continuousWithinAt (hx w hp)
    · intro w hp
      have h := hneedle.continuousAt.tendsto.comp
        ((duration_cont.continuousWithinAt (x := w)).prodMk_nhds (hw w hp).2.tendsto)
      exact h.const_smul ((m / M)⁻¹)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Years.buildBench
  SmoothBranching.ADS.Years.provideMeterID
  SmoothBranching.ADS.Years.provideNeedleID
  SmoothBranching.ADS.Years.provideBenchOK
  SmoothBranching.ADS.Years.provideBenchWet

/-! ## Construction and continuity of the untied pair -/

open Filter Topology Null

variable [Request] [Design] [Scene] [Tie]

section
variable [UIdx] [Horizon] [TieAPI]
variable {v : RawField} {w : Wt (CIdx × Ix.State)}

theorem fits_untie (h : Fits w v) : Fits w (untie v) := by
  rw [eq_sub_of_add_eq (TieAPI.untie_eq v)]
  exact h.sub ((TieAPI.tie_finite (untie v) (untie v)).fits w)

theorem limit_untie {α : Type} {l : Filter α} {f : α → RawField} {t : α → ℝ}
    (h : WLimit w f l v) (g : Tendsto t l (𝓝 tT)) :
    WLimit w (fun a => letI : Horizon := ⟨t a⟩; untie (f a)) l (untie v) := by
  refine ⟨fits_untie h.1, ?_⟩
  simpa only [sub_add_cancel] using (TieAPI.untie_tendsto g h.2.tendsto w).add h.2

end

section
variable [Pace] [Dial] [Fleet] [Cargo] [Kit]

/-- The reversal pair of the normalized field. -/
@[expose, instance_reducible]
public def buildTow : Tow where
  rawUAt w := letI := leg w; Null.untie (rawVAt w)
  pairXAt w := extractPair (letI := leg w; Null.untie (rawVAt w))

section

attribute [local instance] buildTow

public theorem provideTowOK : TowOK where
  u h := by cases h; rfl
  x := rfl

public theorem provideTowWet [Vessel] [CargoWet] [KitCost] [Null.TieAPI] [RunAPI] [RoughAPI] :
    TowWet := by
  have u [Voyage] (s : ℝ) : Ev (WContinuousOn (temp s) rawUAt wet) := by
    exact (CargoWet.v s).mono fun h w hw =>
      letI := leg w
      limit_untie (h w hw) duration_cont.continuousWithinAt
  refine ⟨u, ?_, ?_⟩
  · intro _ s
    filter_upwards [u (s + 0), (rough_extractPair.shift.bound s).maps] with _ h g using h.map g
  · intro _ s
    filter_upwards [u (s + -0.5), (KitCost.v.dag.shift.bound s).maps] with _ h g
    exact (h.map g).congr (fun _ _ => wavePart_extract _)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Years.buildTow
  SmoothBranching.ADS.Years.provideTowOK
  SmoothBranching.ADS.Years.provideTowWet

end

/-! ## Short trajectory: initial bounds -/

section

variable [UIdx] [Horizon] [TieAPI] {k C : ℝ}

/-- In a small-data regime, `u=untie v` has a small and regular
correction term `tie u u`. Temporal regularity on input is sufficient
for full regularity of the correction by the frequency triangle.
To rule out a large branch we use continuity. -/
theorem untie_bound (hk : 0 ≤ k) (hc : 0 ≤ C)
    (hb : ∀ x y a b, Ball 1 x a → Ball 1 y b → Ball 1 (tie x y) (C * a * b))
    {v : RawField} {a : ℝ} (hv : Ball (temp k) v a) (ha : 0 < a)
    (hsmall : C * a < 1 / 4) :
    Ball (full k) (tie (untie v) (untie v)) a := by
  have bound {u} (hu : Ball (temp k) u (a + a)) :
      Ball (full k) (tie u u) (C * (a + a) * (a + a)) := by
    have hu' := hu.wmono (temp.one_le hk)
    have ht : Bd 1 1 (tie u) (C * (a + a)) :=
      ⟨mul_nonneg hc hu'.nonneg, fun hx => hb _ _ _ _ hu' hx⟩
    have hm : MBd (temp k) (full k) (MatOp.pack (tie u)) (C * (a + a) * 1) := by
      refine (MBd.pack ht).change zero_le_one fun j i hji => ?_
      have hle : lam j.1 ≤ tlam i.1.1 := by
        refine le_of_not_gt fun h => ?_
        apply hji
        change tie u (unit i) j = 0
        rw [TieAPI.tie_comm]
        refine TieAPI.triangle u (8 * lam j.1) ?_ j (by linarith only)
        intro l hl
        apply unit_of_ne
        rintro rfl
        linarith only [h, hl, one_le_tlam l.1.1, abs_tau_le l.1.1]
      simpa only [full_apply, temp_apply, Wt.one_apply, div_one, one_mul] using
        Real.rpow_le_rpow (lam_pos j.1).le hle hk
    simpa only [mul_one, MatOp.pack_ap ht.maps hu'.fits] using hm.ap hu
  have gain : C * (a + a) * (a + a) < a := by
    nlinarith only [mul_lt_mul_of_pos_right hsmall ha]
  let u (s : ℝ) := untie (s • v)
  let f (s : ℝ) := wnorm (temp k) (u s)
  have cf : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ =>
      (limit_untie ((WLimit.const hv.fits).rsmul tendsto_id) tendsto_const_nhds).norm
  have h0 : f 0 = 0 := by
    have : untie 0 = 0 := by
      simpa only [map_zero, add_zero] using TieAPI.untie_add 0
    simp only [f, u, zero_smul, this, wnorm_zero]
  have h1 : f 1 ≤ a + a := by
    refine le_of_not_gt fun h => ?_
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc zero_le_one cf.continuousOn
      (show a + a ∈ Set.Icc (f 0) (f 1) from ⟨h0.trans_le (add_nonneg ha.le ha.le), h.le⟩)
    have hs' : Ball (temp k) (s • v) a :=
      (hv.rsmul s).mono (mul_le_of_le_one_left ha.le (by
        simpa only [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2))
    have hc := bound ((fits_untie hs'.fits).self.mono he.le)
    have hb := hs'.sub (hc.wmono (temp_le_full hk))
    rw [← eq_sub_of_add_eq (TieAPI.untie_eq (s • v))] at hb
    exact (hb.wnorm_le.trans_lt (add_lt_add_right gain a)).ne he
  exact (bound ((fits_untie hv.fits).self.mono (by simpa only [f, u, one_smul] using h1))).mono
    gain.le

end

open Leak

section
variable [Sparse]
omit [Tie]

theorem huge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, h⟩ := std_zero_iff.mp hx
  price [h]

theorem paradigm_poly : m ≐[coarse] 1 := by
  price [huge.same_poly]

theorem paradigm_tiny : m ≺[faint] 1 := by
  price [huge.one_strict]

end

attribute [local price_rule coarse] paradigm_poly
attribute [local price_rule faint] paradigm_tiny

open scoped TimePrice

/-- The untied field has unit bandwidth and the expected small size
on the short trajectory. -/
theorem untie_band [Sparse] [Pace] [Timing] [TieAPI] [ShortTie] [BandAPI]
    [Span] [GoodSpan] (hs : Ev (tT = 10 * L)) {v : Hy RawField}
    (hv : ∀ k, MotifOver k faint m v) :
    Bw 1 1 (untie v) ∧ OBall faint 1 (untie v) m := by
  have hp : Ev (∀ t, P t ≤ m ^ (-0.01 : ℝ)) := by
    have g : Ev (2 * N ^ b * m ^ (-gam) ≤ m ^ (-0.01 : ℝ)) := by price []
    filter_upwards [Timing.short, hs, g] with _ h e g t using (h e t).2.2.trans g
  have hm : m ≐[coarse] 1 := by price []
  have bw : Bw 1 1 v := Band.of_motif Axes.one
    (fun k => by simpa only [one_pow, one_mul] using hv k) hm.1
  have lv : OBall faint 1 v m := by
    simpa using (hv 0).bound [] le_rfl
  have g (k : ℕ) : OBall faint (full k) (tie (untie v) (untie v)) m := by
    obtain ⟨a, ha, h⟩ := bw.temp_ball lv hm.2 k
    simp only [one_pow, one_mul] at h
    have e := h.add (.refl m)
    have ht : Ev (m ^ (-0.5 : ℝ) * (a + m) < 1 / 4) := by price [e]
    refine ⟨a + m, ?_, e⟩
    filter_upwards [ShortTie.bound hp, ha, ht] with _ hb h ht
    exact untie_bound (Nat.cast_nonneg _) (Real.rpow_nonneg m_pos.le _) hb
      (h.mono (le_add_of_nonneg_right m_pos.le)) (add_pos_of_nonneg_of_pos h.nonneg m_pos) ht
  have c : FullBw 1 1 (tie (untie v) (untie v)) := Band.of_sob Axes.one
    (fun k => by simpa only [one_pow, one_mul] using g k) hm.1
  have c0 : OBall faint 1 (tie (untie v) (untie v)) m := by
    simpa only [Nat.cast_zero, SobWt.zero] using g 0
  have e : Ev (v - tie (untie v) (untie v) = untie v) :=
    .of_forall (eq_sub_of_add_eq (TieAPI.untie_eq v)).symm
  exact ⟨(bw.sub c.bw).congr e, (lv.sub c0).congr e⟩

/-- Provide initialization below the front-approximation stage. -/
public theorem provideSpring [Sparse] [Pace] [Timing] [Dial] [Fleet] [Vessel]
    [Bench] [Cargo] [Tow] [Aurora] [Meter] [Kit]
    [CargoWet] [TowOK] [BenchOK] [MeterID]
    [TieAPI] [ShortTie] [RunAPI] [KitCost] [MeterAPI] [GraphAPI]
    [RoughAPI] [BandAPI] [SplitAPI] [GalaxyAPI] :
    Spring where
  short := by
    intro _ _ _ _ _ _ _
    have hs : Ev (tT = 10 * L) := by
      filter_upwards [GoodShot.course, AtStart.ev] with _ h g
      rw [h.2, ← Prod.eta (p := control), g, duration_start]
    obtain ⟨bv, lv⟩ := untie_band hs CargoWet.short
    have hu : Ev (untie rawV = rawU) := TowOK.rawU_eq.mono fun h => h.symm
    have bu := bv.congr hu
    have lu := lv.congr hu
    have hm : 1 ≲[coarse] m := paradigm_poly.2
    have hx : Ev (extractPair rawU = pairX) := .of_forall TowOK.x.symm
    have e := rough_extractPair.mono_budget faint.base_le
    have bx := (bu.rough₁ e).congr hx
    refine ⟨BenchOK.strictU (fun i => ?_), BenchOK.strictX (fun i => ?_), ⟨fun F => ?_⟩⟩
    · have h : OMB faint 1 1 (Wide (I := Ix.State) i) 1 :=
        .of_mbd (.of_forall (Wide_narrow i).mbd)
      unfold priceU
      price [(h.ap lu).norm, Timing.mu_lower (mark i), Timing.P_lower (mark i)]
    · have lx : OBall faint 1 pairX m := by
        have ht : OMB faint 1 1 extractPair 1 := by
          simpa only [zero_add, Lane.wt_T, SobWt.zero] using e.shift.bound 0
        simpa only [one_mul] using (ht.ap lu).congr hx
      have wave : OBall faint (full 1) (wavePart pairX) m := by
        have v : Rough faint 1 0 .T .F injectV† :=
          (KitCost.v.dag.order (by norm_num)).mono_budget faint.base_le
        have h := v.shift.bound 1
        simp only [add_zero, Lane.wt_T, Lane.wt_F] at h
        have g := bu.temp_ball lu hm 1
        simp only [one_pow, one_mul, Nat.cast_one] at g
        have hz : Ev (injectV† rawU = wavePart pairX) := hx.mono fun h => by
          rw [← h, wavePart_extract]
        simpa only [one_mul] using (h.ap g).congr hz
      have ell : OBall faint 1 (ellPart pairX) m :=
        rball_ell (v := 1) lx
      have d : Ev (Drawable pairX) := wave.fits.and ell.fits
      have e : DNorm pairX ≲[faint] m := (X_le_full wave).add ell.norm
      have wide := ((DNorm_Wide d i).mono faint.base_le).trans e
      price [wide, Timing.mu_lower (mark i), Timing.amp_lower (mark i), Timing.W_amp (mark i)]
    · price [MeterID.eq, MeterAPI.primer bx]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Years.provideSpring

end

/-!
# Regularity at the coarse bootstrap and below the leakage floor

Implementation of the estimates in `Floor`. Compare ADS Y setup,
especially the conormal bounds due to the classical bootstrap.

* The `Manifest` estimates only use the coarsest bootstrap. We
  start from bounds on the pre-transformation field (`rawV`).
  Getting from this to the pair still involves the quadratic change.
  For this we can also use the bootstrapped low-norm estimates
  *after* the change. See `StandIn`, `iterate`, `upgrade`.
  Also, `Sleep` justifies vanishing (up to errors) far off the active
  region, using triangle support.
* Below the leakage floor we're able to get local representatives
  at specific bandwidths (`Representative`). This is an application
  of how the leakage score tests the pair, including lifting errors
  to stronger norms.

Also recover the coarse u score strictly.
-/

namespace Deck
open scoped FilterAll

open Ultra Micro RM Null Action
open scoped TimePrice

theorem weight_slice {I : Type} {b : Budget} {x : Hy (Arr I)}
    {u v : Hy (Wt I)} {A B : Hy ℝ} {s : Hy (Set I)}
    (hx : OBall b u x A)
    (h : ∀ p : Hy I, Ev (p ∈ s) → v p ≲[b] B * u p) :
    OBall b v (projOp s x) (B * A) := by
  refine hx.dom_mul (fun p => ?_)
  rcases ev_or.mp (Ev.of_forall (em (p ∈ s))) with g | g
  · simp only [← mul_assoc]
    exact (h p g).mul (.of_ev_eq (g.mono fun hp => congrArg _ (projOp_mem x hp)))
  · refine .trans (.of_ev_eq (g.mono fun hp => ?_)) .zero
    rw [projOp_notMem _ hp, norm_zero, mul_zero]

variable [Request] [Design] [Scene]

theorem budgets : faint ≤ coarse := Budget.subpow_le_poly ..

attribute [local price_rule coarse] paradigm_poly
attribute [local price_rule faint] paradigm_tiny budgets

/-! ## Inactive region

The untie operation preserves vanishing off the active interval (up to moot
errors, with a modest buffer). To see this despite error amplification in
a naive recursive estimate, bootstrap smallness itself on the inactive
region: there, locally, the untied field is quadratic in itself.
At each descending frequency step we may shrink this region a little;
errors get squared, so they do not accumulate.
-/

namespace Sleep

/-- Temporal tail. -/
def tail [UIdx] (k : ℕ) : Op (CIdx × Ix.State) (CIdx × Ix.State) :=
  projOp {p | 2 ^ k ≤ 1 + |tau p.1.1|}

theorem tail_zero [UIdx] (x) : tail 0 x = x := by
  funext p
  refine projOp_mem _ ?_
  exact show (2 : ℝ) ^ 0 ≤ 1 + |tau p.1.1| from by simp

def top [UIdx] : ℕ := ⌈d⁻¹⌉₊

theorem pay_top [Sparse] : Ev (m ^ (-2 : ℝ) ≤ 2 ^ top / 4) := by
  unfold top
  have h : 0.5 ≤ Real.log 2 := by
    have g := Real.log_le_sub_one_of_pos (inv_pos.mpr zero_lt_two)
    rw [Real.log_inv] at g
    linarith
  have f : Ev (0.5 * ⌈d⁻¹⌉₊ ≤ Real.log 2 * (⌈d⁻¹⌉₊ : ℝ)) :=
    .of_forall (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  have g : Ev (-10 * Real.log m ≤ d⁻¹) := by price []
  price [g, f]

/-- Search region grows by at least the width at each frequency step. -/
def reach [UIdx] (i : Pane) (k : ℕ) (j : Pane) : Prop :=
  arc (mark i) (mark j) ≤ k * d⁻¹

theorem reach_halo [Sparse] {i j : HPane} {k : Hy ℕ}
    (hk : Ev (k ≤ top)) (hj : Ev (reach i k j)) : Halo i j := by
  have hp : Ev (0 ≤ arc (mark i) (mark j)) := .of_forall (arc_nonneg ..)
  unfold top at hk
  unfold reach at hj
  unfold Halo
  price [hk, hj, hp]

variable [GalaxyAPI]

theorem reach_wide [UIdx] {i j l k} (h : reach i k j) (hl : l ∈ wideSet j) :
    reach i (k + 1) l := by
  rw [reach, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact (arc_triangle ..).trans (add_le_add h ((mem_wideSet ..).mp hl))

section
variable [UIdx]

theorem tail_low {x : StateField} (k : ℕ)
    (h : ∀ p : CIdx × Ix.State, 2 ^ k / 4 ≤ lam p.1 → x p = 0)
    (i : Pane) : tail k (pane i x) = 0 := by
  classical
  funext p
  rw [Pi.zero_apply, tail, projOp_apply]
  split
  · next hp =>
      change 2 ^ k ≤ 1 + |tau p.1.1| at hp
      by_contra hn
      obtain ⟨l, hl, ne⟩ := (pane_narrow i).ap_band hn
      apply ne
      apply h
      have g₁ := (abs_sub_abs_le_abs_sub ..).trans hl
      have g₂ := (abs_tau_le l).trans (tlam_le_lam (l, p.1.2))
      change 2 ^ k / 4 ≤ lam (l, p.1.2)
      linarith only [hp, g₁, g₂, one_le_lam (l, p.1.2)]
  · rfl

variable [Horizon] [Tie] [TieAPI]

theorem tail_step (x y : StateField) (k : ℕ) (i : Pane) :
    tail k (pane i (tie x y)) = tail k (pane i (tie (tail (k + 1) x) y)) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  apply tail_low
  rw [show (2 : ℝ) ^ k / 4 = 2 ^ (k + 1) / 8 by ring]
  apply TieAPI.triangle
  intro p hp
  rw [Pi.sub_apply, tail, projOp_mem, sub_self]
  exact hp

theorem tail_both (x : StateField) (k : ℕ) (i : Pane) :
    tail k (pane i (tie x x)) =
      tail k (pane i (tie (tail (k + 1) x) (tail (k + 1) x))) := by
  rw [tail_step, TieAPI.tie_comm]
  exact tail_step ..

end

/-- At this step, estimate each pane tail on the search region. -/
def Small [UIdx] (i : Pane) (x : StateField) (A : ℝ) (k : ℕ) : Prop :=
  ∀ j, reach i k j → Ball 1 (tail k (pane j x)) A

theorem next_wide [UIdx] {x : StateField} {A i k j}
    (hp : 0 ≤ A) (h : Small i x A (k + 1)) (hj : reach i k j) :
    Ball 1 (tail (k + 1) (Wide j x)) (paneCount * A) := by
  rw [Wide_sum, MatOp.sum_ap, map_sum]
  refine (Ball.sum fun l hl => h l (reach_wide hj hl)).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hp
  exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

variable [Sparse] [Span] [Tie] [TieAPI] {i : HPane} {x : Hy StateField}
variable (bound : ∀ {A : Hy ℝ} {y : Hy StateField}, OBall faint 1 y A →
  OBall faint 1 (tie y y) (m ^ (-50 : ℝ) * A * A))
variable (local_eq : ∀ j : HPane, Halo i j →
  Agree x (-tie (Wide j x) (Wide j x)) j)
include bound local_eq

/-- For any sufficiently small price still above the moot region,
all the frequency steps work with that price. Argue by reverse induction,
starting above the frequencies where the correction contributes.
Crucially, in the step we get to square the smallness. -/
theorem small {A : Hy ℝ} (hp : Ev (0 ≤ A ∧ A ≤ m ^ 100)) (hs : 1 ≲[coarse] A) :
    Ev (Ball 1 (pane i x) A) := by
  have loop : Ev (∀ k ≤ top, (k < top → Small i x A (k + 1)) → Small i x A k) := by
    refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ev_imp.mpr fun ih =>
      ev_forall'.mpr fun j => ev_imp.mpr fun hj => ?_
    let q : Hy StateField := tie (Wide j x) (Wide j x)
    have near : Moot (pane j (x - -q)) :=
      (local_eq j (reach_halo hk hj)).moot_pane
    have bad : Ev (Ball 1 (pane j (x - -q)) (A / 2)) := by
      obtain ⟨a, ha, err⟩ := near
      have pay : Ev (a ≤ A / 2) := by price [err, hs, hp.left]
      exact filter_all _ => (¡ha).mono ¡pay
    suffices good : Ev (Ball 1 (tail k (pane j q)) (A / 2)) by
      filter_upwards [bad, good] with idx hb hg
      have ht : Ball 1 (tail k (pane j (x - -q))) (A / 2) := hb.proj _
      simpa only [sub_neg_eq_add, map_add, add_sub_cancel_right, add_halves] using ht.sub hg
    rcases ev_or.mp (hk.mono fun g => g.eq_or_lt) with he | hl
    · filter_upwards [he, hp, pay_top] with idx he ha fee
      rw [he, tail_low]
      · exact Ball.zero.mono (div_nonneg ha.1 zero_le_two)
      · exact fun p gp => TieAPI.tie_high _ _ p (fee.trans gp)
    · have newer := ev_imp.mp ih hl
      have cut : OBall faint 1 (tail (k + 1) (Wide j x)) A := by
        refine ⟨paneCount * A, filter_all _ => next_wide (¡hp).1 ¡newer ¡hj, ?_⟩
        price [paneCount_faint]
      obtain ⟨a, ba, h⟩ := bound cut
      have pay : Ev (a ≤ A / 2) := by price [h, hp]
      filter_upwards [ba, pay] with idx ba pay
      dsimp only [q]
      rw [tail_both]
      exact ((pane_narrow _).mbd.ap ba).mono (by rwa [one_mul]) |>.proj _
  filter_upwards [loop] with idx step
  have last := step top le_rfl (fun h => (lt_irrefl _ h).elim)
  have first : Small i x A 0 :=
    Nat.decreasingInduction (motive := fun k _ => Small i x A k)
      (fun k hk ih => step k hk.le (fun _ => ih)) last (Nat.zero_le _)
  simpa only [tail_zero] using first i (by simp [reach])

theorem moot : Moot (pane i x) := by
  have crude : Ev (Ball 1 (pane i x) (m ^ 100)) :=
    small bound local_eq (by price []) (by price [])
  refine RBall.iff.mpr ⟨crude.mono (fun g => g.fits), Or.inr ?_⟩
  let f : Hy ℝ := wnorm 1 (pane i x)
  intro (bad : 1 ≲[coarse] f)
  have cap : Ev (0 ≤ f ∧ f ≤ m ^ 100) :=
    crude.mono fun g => ⟨wnorm_nonneg .., g.wnorm_le⟩
  have sharper : Ev (f ≤ f / 2) :=
    (small (A := f / 2) bound local_eq (by price [cap]) (by price [bad])).mono fun g => g.wnorm_le
  price [bad, sharper, cap.left]

end Sleep

/-! ## Auxiliary estimates -/

variable {I : Type}

/-- If all wide windows have polynomial size, so does the whole field. -/
theorem from_wide [GalaxyAPI] [BrightSky] [Fintype I]
    {x : Hy (CField I)} (hx : Ev (Fits 1 x))
    (h : ∀ i : HPane, OBall coarse 1 (Wide i x) 1) :
    OBall coarse 1 x 1 := by
  let a : Hy ℝ := wnorm 1 x
  refine RBall.iff.mpr ⟨hx, ?_⟩
  by_contra (bad : ¬ a ≲[coarse] 1)
  let y : Hy (CField I) := (a⁻¹ : ℝ) • x
  have hxa : OBall coarse 1 x a := .of_ball (hx.mono fun g => g.self)
  have hy : OBall coarse 1 y 1 := (hxa.rsmul .rfl).trans (by aprice [])
  have hm : Moot y := by
    apply moot_of_agree_zero
    intro i
    refine (agree_Wide i hy).symm.trans (agree_of_moot ?_)
    have h₁ : OBall coarse 1 (Wide i y) (a⁻¹ * 1) :=
      ((h i).rsmul .rfl).congr
        (.of_forall ((LinearMap.restrictScalars ℝ (Wide i).run).map_smul (a⁻¹ : ℝ) x).symm)
    exact h₁.trans_rel (by aprice [bad])
  have ne : Ev (a ≠ 0) := by aprice [bad]
  have hn : a ≺₀[coarse] a * 1 :=
    ((hm.rsmul .rfl).congr (ne.mono fun g => smul_inv_smul₀ g x)).norm
  aprice [hn, ne]

theorem wide_sum [GalaxyAPI] [Sparse] (i : HPane)
    {x : [UIdx] → Pane → CField I} {A : Hy ℝ}
    (h : ∀ j : HPane, Ev (j ∈ wideSet i) → OBall faint 1 (x j) A) :
    OBall faint 1 (∑ j ∈ wideSet i, x j) A := by
  have fit : Ev (∀ j ∈ wideSet i, Fits 1 (x j)) :=
    ev_forall'.mpr fun j => ev_imp.mpr fun hj => (h j hj).fits
  have peak : Ev (∃ j ∈ wideSet i, ∀ k ∈ wideSet i, wnorm 1 (x k) ≤ wnorm 1 (x j)) :=
    (Galaxy.refl i).wide.mono fun hi => Finset.exists_max_image _ _ ⟨_, hi⟩
  obtain ⟨j, hj⟩ := ev_exists'.mp peak
  refine ⟨paneCount * wnorm 1 (x j), ?_, ?_⟩
  · filter_upwards [fit, hj] with idx g e
    refine (Ball.sum fun k hk => (g k hk).self.mono (e.2 k hk)).mono ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
      (wnorm_nonneg ..)
  · simpa only [one_mul] using paneCount_faint.mul (h j hj.left).norm

open Leak

omit [Request] [Design] [Scene] in
theorem weak_dual [Period] {x : RunField} (hx : Fits 1 x) :
    Ball (temp 1)⁻¹ x (weakSize x) := by
  have h₁ := (mbd_sumLeft 1).maps.ap hx
  have h₂ := ((mbd_sumRight 1).maps.ap hx).wmono
    (temp.le_one (show (-0.5 : ℝ) ≤ 0 from by norm_num))
  have w := h₁.self.wmono (temp.le_one (show (-1 : ℝ) ≤ 0 from by norm_num))
  have e := h₂.self.wmono (temp.mono (show (-1 : ℝ) ≤ -0.5 from by norm_num))
  rw [← temp.neg]
  nth_rw 1 [← sumPair_parts x]
  exact (((mbd_sumLeft_dag (tempFreq (-1))).ap w).mono (one_mul _).le).add
    (((mbd_sumRight_dag (tempFreq (-1))).ap e).mono (one_mul _).le)

theorem weak_moot {x : Hy RunField}
    (hx : OBall coarse (temp 1) x 1) (h : weakSize x ≺[coarse] 1) : Moot x := by
  have g : Ev (Fits 1 x) := filter_all _ => (¡hx.fits).wmono (temp.one_le zero_le_one)
  obtain ⟨A, ha, hA⟩ := hx
  have n : Ev (wnorm 1 x ^ 2 ≤ weakSize x * A) := by
    filter_upwards [g, ha] with idx gx ax
    have k := (weak_dual gx).pair_le ax
    rwa [gx.pair_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at k
  exact RBall.iff.mpr ⟨g, by aprice [h, hA, n]⟩

theorem arc_halo {i j : HPane} (h : Halo i j) :
    Ev (arc (mark i) (mark j) ≤ d ^ (-4 : ℝ)) := by
  unfold Halo at h
  price [h]

section
variable [Sparse] [Pace] [Timing] [Span] [GoodSpan]

def fee [UIdx] (i : Pane) (k : ℕ) : ℝ := mu (mark i) * P (mark i) ^ k

attribute [local price_def] fee

omit [Sparse] in
theorem out_of_history {i j : HPane} (h : Halo i j)
    (g : Ev (mark i ∉ Set.Icc (-1.5 * L) (tT + 2.5 * L))) :
    Ev (mark j ∉ history) := by
  have near : Ev (|fold (mark i - mark j)| ≤ L / 2) := by
    change Ev (arc (mark i) (mark j) ≤ _)
    price [arc_halo h]
  filter_upwards [near, Timing.room, g] with idx hn room far
  intro hj
  apply far
  have t : fold (mark i - mark j) + mark j ∈ Set.Icc (-1.5 * L) (tT + 2.5 * L) := by
    obtain ⟨a, b⟩ := abs_le.mp hn
    constructor <;> linarith only [a, b, hj.1, hj.2]
  have heart : fold (mark i - mark j) + mark j ∈ hearth := by
    constructor <;> linarith only [t.1, t.2, L_pos]
  have e : fold _ = _ := room.fold_eq heart
  rw [fold_fold_add, sub_add_cancel, fold_mark] at e
  rwa [← e] at t

theorem P_poly (t : Hy ℝ) : P t ≐[coarse] 1 := by
  price [Timing.P_lower t, Timing.P_upper t]

theorem mu_poly (t : Hy ℝ) : mu t ≐[coarse] 1 := by
  price [Timing.mu_lower t, Timing.mu_upper t]

theorem fee_poly (i : HPane) (k : ℕ) : fee i k ≐[coarse] 1 := by
  unfold fee
  constructor
  · simpa only [one_pow, mul_one] using (mu_poly (mark i)).1.mul ((P_poly (mark i)).1.pow k)
  · simpa only [one_pow, mul_one] using (mu_poly (mark i)).2.mul ((P_poly (mark i)).2.pow k)

omit [Sparse] in theorem fee_halo {i j : HPane} (h : Halo i j) (k : ℕ) :
    fee i k ≲ fee j k := by
  have g := Timing.drift (mark i) (mark j) (arc_halo h)
  unfold fee
  exact Bound.mul (by price [g.right.left]) (Bound.pow (by price [g.left]) _)

theorem rise (i : HPane) {x : Hy (CField I)}
    (lo : OBall faint 1 x (fee i 1))
    (hi : OBall faint (temp ((D - 1 : ℕ) : ℝ)) x (fee i (4 * D))) :
    OBall faint (temp 1) x (fee i 6) := by
  let s : Hy (Set (CIdx × I)) := {p | tlam p.1.1 ≤ P (mark i) ^ 5}
  have lp : OBall faint (temp 1) (projOp s x) ((P (mark i) ^ 5) * fee i 1) := by
    refine weight_slice lo (fun p hp => ?_)
    simp only [Wt.one_apply, mul_one, temp_apply, Real.rpow_one]
    exact .of_le (.of_forall (tlam_pos _).le) hp
  have hp : OBall faint (temp 1) (projOp sᶜ x)
      ((P (mark i) ^ (4 * D))⁻¹ * fee i (4 * D)) := by
    refine weight_slice hi (fun p hp => ?_)
    simp only [temp_apply, Real.rpow_one]
    change Ev (¬ tlam p.1.1 ≤ P (mark i) ^ 5) at hp
    price [hp, Timing.P_lower (mark i)]
  exact ((lp.trans (by price [])).add (hp.trans (by price [Timing.P_lower (mark i)]))).congr
    (.of_forall (projOp_add_compl ..))

theorem amp_poly (t : Hy ℝ) : amp t ≐[coarse] 1 := by
  price [Timing.mu_lower t, Timing.amp_lower t, Timing.amp_upper t]

theorem cap_poly (t : Hy ℝ) : amp t * N ^ eta ≐[coarse] 1 := by
  price [amp_poly t]

end

attribute [local price_def] fee

/-! ## Stand-ins -/

/-- A controlled substitute input for the quadratic correction. -/
structure StandIn (u : Hy RawField) (i : HPane) (y : Hy RawField) (A : Hy ℝ) : Prop where
  here : Around y i
  ball : OBall faint 1 y A
  scale : A ≐[coarse] 1
  matchUp : Agree y u i

theorem StandIn.coarse_ball {u y : Hy RawField} {A : Hy ℝ} {i : HPane}
    (h : StandIn u i y A) : OBall coarse 1 y 1 :=
  (h.ball.mono budgets).trans h.scale.1

section
variable [Kit] [RunAPI] [RoughAPI]

theorem extract_bdd : OMB coarse 1 1 extractPair 1 := by
  simpa only [zero_add, Lane.wt_T, SobWt.zero] using
    (rough_extractPair.shift.bound 0).mono coarse.base_le

theorem inject_bdd (b : Budget) :
    OMB b (Lane.T.wt 0.5) 1 injectPair 1 := by
  simpa only [zero_add, Lane.wt_T, SobWt.zero] using
    (rough_injectPair.shift.bound 0).mono b.base_le

theorem inject_ball {b : Budget} {x : Hy RunField} {A : Hy ℝ}
    (hx : OBall b (temp 1) x A) :
    OBall b 1 (injectPair x) A := by
  have op : OMB b (temp 1) 1 injectPair 1 := (inject_bdd b).wmono_ev
    (.of_forall (temp.mono (by norm_num))) (.of_forall le_rfl)
  simpa only [one_mul] using op.ap hx

variable [GalaxyAPI] [BrightSky]

theorem standIn_of_inject {u : Hy RawField} {i : HPane} {x z : Hy RunField} {A : Hy ℝ}
    (hu : Ev (injectPair x = u)) (hx : OBall coarse (temp 1) x 1)
    (hz : OBall faint (temp 1) z A) (hA : A ≐[coarse] 1)
    (hr : Around z i) (ha : Agree z x i) :
    StandIn u i (injectPair z) A := by
  have hz' := (hz.mono budgets).trans hA.1
  exact ⟨hr.op_high deep_injectPair (inject_bdd _) (s := 1) hz' zero_le_one (by norm_num),
    inject_ball hz, hA, (ha.op_high deep_injectPair (inject_bdd _)
      (s := 1) (hz'.sub hx) zero_le_one (by norm_num)).trans (.of_ev_eq hu)⟩

variable [Sparse] [Pace] [Timing] [Span] [GoodSpan]

/-- Strong output of the floor-level bandwidth condition. -/
theorem meter_lift [JointAPI] [GraphAPI] [AlignedAPI] [BandAPI]
    [Meter] [MeterAPI] {u : Hy RawField} {x : Hy RunField} (i : HPane)
    (hu : Ev (injectPair x = u)) (gx : Ev (Aligned 0.01 x))
    (lx : OBall coarse 1 x 1)
    (hx : OBall coarse (temp 1) x 1)
    (hxw : OBall coarse (temp 1) (Wide i x) 1)
    (hc : DNorm (Wide i x) ≲[faint] amp (mark i) * N ^ eta)
    (hs : score x ≺[coarse] 1) (hi : 1 ≲[coarse] W (mark i)) :
    ∃ z : Hy RunField, Around z i ∧ Ev (Aligned 0.04 z) ∧
      Bw (bootL (mark i)) (bootP (mark i)) z ∧
      Moot (z - Wide i x) ∧ DNorm (z - Wide i x) ≺[coarse] 1 ∧
      DNorm z ≲[faint] amp (mark i) * N ^ eta ∧
      StandIn u i (injectPair z) (amp (mark i) * P (mark i) ^ 2) := by
  obtain ⟨z, hr, gz, bz, hb, e⟩ := MeterAPI.approximate lx gx i
  have gw : Ev (Aligned 0.04 (Wide i x)) :=
    gx.mono fun g => (g.aligned_Wide i).mono (by norm_num)
  have slim : (0.04 : ℝ) < 1 := by norm_num
  have dw : Ev (Drawable (Wide i x)) :=
    filter_all _ => Drawable.of_cone slim (¡gw).cone ¡hxw.fits
  have lz : OBall faint 1 z (amp (mark i) * N ^ eta) := by
    refine RBall.iff.mpr ⟨bz.fits, hb.trans (.trans ?_ hc)⟩
    exact .of_le (.of_forall (wnorm_nonneg ..)) (dw.mono fun g => g.l2.wnorm_le)
  have hz : OBall faint (temp 1) z (amp (mark i) * P (mark i) ^ 2) := by
    have hv := bz.temp_ball lz (cap_poly _).2 1
    rw [Nat.cast_one] at hv
    refine hv.trans ?_
    unfold bootP
    price [Timing.P_lower (mark i)]
  have ap : amp (mark i) * P (mark i) ^ 2 ≐[coarse] 1 := by
    price [amp_poly (mark i), P_poly (mark i)]
  have hz' := (hz.mono budgets).trans ap.1
  have hm : Moot (z - Wide i x) := by
    simpa only [neg_sub] using (weak_moot (hxw.sub hz') (by price [e, hs, hi])).neg
  have gd := (gz.and gw).mono fun g => (g.1.sub g.2).cone
  have hd := DNorm_moot slim gd (hz'.sub hxw) hm
  have ar : Agree z x i := .trans (.of_moot hm) (agree_Wide _ lx)
  refine ⟨z, hr, gz, bz, hm, hd, ?_, standIn_of_inject hu hx hz ap hr ar⟩
  refine .trans ?_ (.add (show DNorm (z - Wide i x) ≲[faint] amp (mark i) * N ^ eta
    from by price [hd, cap_poly (mark i)]) hc)
  apply Budget.Bound.of_le (.of_forall (DNorm_nonneg _))
  filter_upwards [dw, gd, (hz'.sub hxw).fits] with idx aw ad af
  simpa only [sub_add_cancel] using DNorm_add_le (Drawable.of_cone slim ad af) aw

/-! ## Iterating coarse stand-ins

First use the bootstrapped estimate on `rawU`. This buys a very crude
regularity bound on nearby `pairX`; in the main region we interpolate
it with the stronger low norm bound also bootstrapped there. Thus here
we can inject an improved stand-in. Off the main region, the frequency
scale `P` is so low that the original stand-ins suffice.
-/

/-- Can locally replace inputs with a price such that the output
of the quadratic correction should then fit within fee k. -/
def Covered (u : Hy RawField) (k : ℕ) : Prop :=
  ∀ i : HPane, ∃ (y : Hy RawField) (A : Hy ℝ),
    StandIn u i y A ∧ A * A * P (mark i) ^ (20 + D) ≲[faint] fee i k

theorem iterate {x : Hy RunField} {u : Hy RawField}
    (hu : Ev (injectPair x = u))
    (lu : OBall coarse 1 u 1)
    (lx : OBall coarse 1 x 1)
    (hx : OBall coarse (temp 1) x 1)
    (dx : ∀ i : HPane, Ev (Drawable (Wide i x)))
    (bu : ∀ i : HPane, OBall faint 1 (Wide i u) (fee i (D + 200)))
    (bx : ∀ i : HPane, Ev (W (mark i) * DNorm (Wide i x) ≤ N ^ eta))
    (lift : Covered u (4 * D) → ∀ i : HPane,
      OBall faint (temp ((D - 1 : ℕ) : ℝ)) (Wide i x) (fee i (4 * D))) :
    Covered u (D + 120) := by
  have first (i : HPane) : StandIn u i (Wide i u) (fee i (D + 200)) :=
    ⟨around_Wide i lu, bu i, fee_poly .., agree_Wide i lu⟩
  have rough : Covered u (4 * D) := by
    intro i
    refine ⟨_, _, first i, ?_⟩
    price [Timing.mu_upper (mark i), Timing.P_lower (mark i)]
  intro i
  have m := Timing.mu_upper (mark i)
  have p := Timing.P_lower (mark i)
  by_cases main : Ev (W (mark i) * mu (mark i) = 1)
  · have lo : OBall faint 1 (Wide i x) (fee i 1) := by
      refine ⟨_, (dx i).mono (fun g => g.l2), ?_⟩
      have p₀ : Ev (0 ≤ DNorm (Wide i x)) := .of_forall (DNorm_nonneg _)
      price [p₀, bx i, main, p]
    have hi := rise i lo (lift rough i)
    refine ⟨_, _, standIn_of_inject hu hx hi (fee_poly ..)
      (around_Wide i lx) (agree_Wide i lx), ?_⟩
    price [m, p]
  · refine ⟨_, _, first i, ?_⟩
    price [m, p, Timing.low (mark i) (ev_not.mpr main)]

end

/-! ## Assemble local estimates from stand-ins -/

omit [Scene] in theorem below : D - 1 < D := Nat.sub_lt D_pos Nat.one_pos

section
variable [ConAPI] [Fintype I]

theorem one_temp {k : ℕ} {b : Budget} {A : Hy ℝ} {x : Hy (CField I)}
    (h : MotifOver k b A x) (hk : 1 ≤ k) :
    OBall b (temp 1) x A := by
  simpa only [Nat.cast_one] using (h.lower hk).temp

theorem negligible {x : Hy (CField I)} {A : Hy ℝ}
    (hx : Motif D x) (hm : Moot x) (ha : 1 ≲[coarse] A) :
    MotifOver (D - 1) faint A x := by
  obtain ⟨B, hB, b⟩ := hx.interp_little hm below
  obtain ⟨C, hC, c⟩ := b.tighten
  refine (c.mono_budget faint.base_le).mono ?_
  aprice [hB, hC, ha, budgets]

variable [GalaxyAPI] [RoughAPI]

theorem wide_coarse (i : HPane) {x : Hy (CField I)} (hx : Motif D x) :
    Motif D (Wide i x) :=
  hx.rough₁ (coeff_WideFn _ i).rough_scalarOp

variable [Sparse] [Pace] [Timing] [Span] [GoodSpan]

/-- If one can produce representatives with a certain bill on each pane,
this is enough to realize the desired estimate on the actual wide windows,
with a loss of one derivative to interpolation on the negligible errors. -/
theorem wide_from_locals {x : Hy (CField I)} (hx : Motif D x) (k : ℕ)
    (h : ∀ j : HPane, ∃ y : Hy (CField I), Agree y x j ∧ MotifOver D faint (fee j k) y)
    (i : HPane) :
    MotifOver (D - 1) faint (fee i k) (Wide i x) := by
  have step (j : HPane) (g : Halo j i) :
      MotifOver (D - 1) faint (fee i k) (pane j x) := by
    obtain ⟨y, a, hy⟩ := h j
    have c := fee_poly j k
    have diff := hx.sub ((hy.mono_budget budgets).mono c.1)
    have err : MotifOver (D - 1) faint (fee j k) (pane j (x - y)) :=
      negligible (diff.rough₁ (coeff_paneFn _ j).rough_scalarOp) a.symm.moot_pane c.2
    have rep := (hy.lower below.le).rough₁ (coeff_paneFn _ j).rough_scalarOp
    refine ((err.add rep).mono ?_).congr (.of_forall ?_)
    · aprice [fee_halo g k]
    · intro _
      rw [map_sub]
      exact sub_add_cancel ..
  refine ⟨(wide_coarse i hx).conorm, fun l hl => ?_⟩
  let w : [UIdx] → Pane → CField I := fun j => wordsOp (l.map omegaOp) (pane j x)
  have s := wide_sum (x := w) i (fun j hj => (step j (halo_of_wide hj).symm).bound l hl)
  refine s.congr (.of_forall ?_)
  intro _
  rw [Wide_sum, MatOp.sum_ap, map_sum]

end

/-- The amp cap from alternative estimates. -/
theorem close_cap [Pace] [Timing] [Span] [GoodSpan]
    {x : Hy ℝ} {i : HPane}
    (h : x ≲[faint] fee i (D + 120))
    (g : W (mark i) * x ≲[faint] N ^ eta) :
    x ≲[faint] amp (mark i) * N ^ eta := by
  unfold amp
  price [h, g, Timing.P_lower (mark i)]

section
variable [Pace] [Tie] [TieTransferAPI] [Span] [GoodSpan]

/-- Replace the quadratic inputs locally. -/
theorem agree_tie {u y : Hy RawField} {i : HPane}
    (hu : OBall coarse 1 u 1) (hy : OBall coarse 1 y 1) (a : Agree y u i) :
    Agree (tie y y) (tie u u) i :=
  tie_transfer.agree hy hy hu hu a a

variable [ConAPI] [GalaxyAPI] [BrightSky] [RoughAPI]
variable [Sparse] [Timing]
variable [Kit] [RunAPI]

theorem upgrade {v u : Hy RawField} {x : Hy RunField} {k : ℕ}
    (eu : Ev (u = v - tie u u)) (ex : Ev (x = extractPair u))
    (hv : Motif D v) (hu : Motif D u) (hx : Motif D x)
    (wv : ∀ i : HPane, MotifOver D faint (fee i k) (Wide i v))
    (hc : Covered u k) :
    (∀ i : HPane, MotifOver (D - 1) faint (fee i k) (Wide i u)) ∧
      (∀ i : HPane, MotifOver (D - 1) faint (fee i k) (Wide i x)) := by
  -- Build the local representative for u.
  have loc (i : HPane) :
      ∃ w : Hy RawField, Agree w u i ∧ MotifOver D faint (fee i k) w := by
    obtain ⟨y, A, h, hp⟩ := hc i
    have ht := tie_transfer.crude h.ball h.ball h.scale h.scale (.inl h.here) D
    refine ⟨Wide i v - tie y y, ?_, (wv i).sub (ht.mono hp)⟩
    exact ((agree_Wide i hv.ball).sub
      (agree_tie hu.ball h.coarse_ball h.matchUp)).trans (Agree.of_ev_eq eu).symm
  -- Transport it to x.
  refine ⟨wide_from_locals hu k loc, wide_from_locals hx k (fun i => ?_)⟩
  obtain ⟨w, a, hw⟩ := loc i
  refine ⟨extractPair w, ?_, hw.rough₁ (rough_extractPair.mono_budget faint.base_le)⟩
  have bw := (hw.ball.mono budgets).trans (fee_poly ..).1
  exact (a.op deep_extractPair extract_bdd (bw.sub hu.ball)).trans (Agree.of_ev_eq ex).symm

/-- Vanishing on the inactive region, from the sleep argument. -/
theorem inactive [TieAPI]
    {v u : Hy RawField} {x : Hy RunField}
    (eu : Ev (u = v - tie u u)) (ex : Ev (x = extractPair u))
    (hv : OBall coarse 1 v 1) (hu : Motif D u)
    (zero : ∀ i : HPane, Ev (mark i ∉ history) → Moot (Wide i v))
    (i : HPane) (hi : Ev (mark i ∉ Set.Icc (-1.5 * L) (tT + 2.5 * L))) :
    Moot (Wide i x) := by
  have gu (j : HPane) (h : Halo i j) : Moot (pane j u) := by
    refine Sleep.moot (fun b => tie_transfer.bound b b) ?_
    intro k hk
    have a := agree_Wide k hu.ball
    have b : Agree v 0 k := (agree_Wide k hv).symm.trans
      (agree_of_moot (zero k (out_of_history (h.trans hk) hi)))
    have z := (Agree.of_ev_eq eu).trans
      (b.sub (agree_tie hu.ball (wide_coarse k hu).ball a).symm)
    simpa only [zero_sub] using z
  have gx (j : HPane) (h : Halo i j) : Agree x 0 j := by
    have a : Agree u 0 j := by
      intro k hk
      simp only [sub_zero]
      exact gu k (h.trans hk.halo)
    have b := a.op deep_extractPair extract_bdd (by simpa only [sub_zero] using hu.ball)
    simpa only [map_zero] using (Agree.of_ev_eq ex).trans b
  simpa only [sub_zero] using moot_Wide gx

end

/-! ## Manifest -/

variable [Pace] [Dial] [Fleet] [Vessel] [Bench] [Cargo] [Tow] [Kit] [Tie]

theorem manifest [Sparse] [Timing]
    [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky]
    [RunAPI] [AlignedAPI] [TieAPI] [TieTransferAPI]
    [GraphAPI] [JointAPI]
    [Aurora] [BenchOK] [TowOK]
    [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded]
    (hv : Motif D rawV)
    (bar : Ev (cbar rawV = rawV)) (wall : Ev (reflectState .wall rawV = rawV))
    (wv : ∀ i : HPane, MotifOver D faint (fee i (D + 110)) (Wide i rawV))
    (zero : ∀ i : HPane, Ev (mark i ∉ history) → Moot (Wide i rawV)) :
    Manifest := by
  -- Identities and base regularity.
  have eu := TowOK.rawU_eq
  have ex : Ev (pairX = extractPair rawU) := .of_forall TowOK.x
  have v : Ev (rawV = tied rawU) := eu.mono fun g => by
    rw [g, tied, TieAPI.untie_eq]
  have u : Ev (rawU = rawV - tie rawU rawU) := v.mono fun g => eq_sub_iff_add_eq.mpr g.symm
  have fit : Ev (Fits 1 rawU) := by
    filter_upwards [u, hv.ball.fits] with _ e f
    rw [e]
    exact f.sub ((TieAPI.tie_finite ..).fits _)
  have wu (i : HPane) : OBall faint 1 (Wide i rawU) (fee i (D + 200)) := by
    refine RBall.of_ball ?_
    filter_upwards [fit, BenchOK.boundU] with idx f b
    exact ((Wide_narrow i).mbd.maps.ap f).self.mono (b i)
  have lu := from_wide fit fun i => ((wu i).mono budgets).trans (fee_poly ..).1
  have hu : Motif D rawU :=
    (hv.sub (tie_transfer.motif lu lu D)).congr (u.mono fun g => g.symm)
  have hx : Motif D pairX :=
    (hu.rough₁ (rough_extractPair.mono_budget coarse.base_le)).congr (ex.mono fun g => g.symm)
  have inj : Ev (injectPair pairX = rawU) := by
    filter_upwards [ex, inject_extract hu.conorm] with _ ex e
    rwa [ex]
  have align : Ev (Aligned 0.01 pairX) := by
    have a := aligned_extract hu.conorm
      (filter_all _ => by rw [¡eu, TieAPI.reflect_untie, ¡wall])
      (filter_all _ => by rw [¡eu, TieAPI.bar_untie, ¡bar])
    filter_upwards [ex, a] with _ ex g
    rwa [ex]
  have cone (i : HPane) := align.mono fun g => (g.aligned_Wide i).cone
  -- Iterate to get the desired bill.
  have bx (i : HPane) := BenchOK.boundX.mono fun g => g i
  have hc : Covered rawU (D + 120) := by
    refine iterate inj lu hx.ball (one_temp hx D_pos) ?_ wu bx ?_
    · intro i
      filter_upwards [cone i, (one_temp (wide_coarse i hx) D_pos).fits] with _ g h
      exact .of_cone (by norm_num) g h
    · intro cover i
      exact ((upgrade u ex hv hu hx
        (fun j => (wv j).mono (by price [Timing.P_lower (mark j)])) cover).2 i).temp
  have w (i : HPane) : MotifOver D faint (fee i (D + 120)) (Wide i rawV) :=
    (wv i).mono (by price [Timing.P_lower (mark i)])
  obtain ⟨wu', wx⟩ := upgrade u ex hv hu hx w hc
  refine ⟨v, ex, inj, align, hv, hu, hx, fun i => (w i).lower below.le, wu', wx, ?_,
    inactive u ex hv.ball hu zero⟩
  intro i
  exact close_cap (DNorm_le_temp (by norm_num) (cone i) (one_temp (wx i) (by price [])))
    (.of_le (.of_forall (mul_nonneg (W_pos _).le (DNorm_nonneg _))) (bx i))

/-! ## Representative -/

section
variable [Lens] [Meter] [MeterID] [TopMeter] [Sparse]

section
variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sealed]

omit [Vessel] [Cargo] [Kit] [Tie] in
theorem little : score pairX ≺[coarse] 1 := by
  obtain ⟨_, _, _, _, _, h⟩ := TopMeter.top pairX
  refine huge.strict_poly_iff.mpr (fun r g => ?_)
  obtain ⟨c, e⟩ := std_zero_iff.mp g
  obtain ⟨n, hn⟩ := exists_nat_gt c
  have ge : Ev (score pairX ≤ m ^ n) := by
    filter_upwards [MeterID.eq, Sealed.leak n] with idx eq l using eq ▸ l
  price [ge, h.left, e, hn]

omit [Vessel] in
theorem representative [Timing] [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky]
    [RunAPI] [AlignedAPI] [TieTransferAPI] [GraphAPI] [JointAPI] [BandAPI] [MeterAPI]
    (h : Manifest) (i : HPane) (hi : 1 ≲[coarse] W (mark i)) :
    ∃ z : Hy RunField, Representative i z := by
  have wide := one_temp (wide_coarse i h.motifX) D_pos
  obtain ⟨z, here, align, bw, n, err, cap, stand⟩ :=
    meter_lift i h.inject h.aligned h.motifX.ball (one_temp h.motifX D_pos) wide
      (h.cap i) little hi
  refine ⟨z, n, err, here, bw, align, cap, ?_, ?_⟩
  · exact (stand.matchUp.add
      (agree_tie h.motifU.ball stand.coarse_ball stand.matchUp)).trans
        (Agree.of_ev_eq h.v).symm
  · intro k _
    have raw := bw.rough₁ (rough_injectPair.mono_budget faint.base_le)
    have lin := raw.motif_amp stand.ball stand.scale.2 k
    have quad := tie_transfer.crude stand.ball stand.ball stand.scale stand.scale
      (.inl stand.here) k
    have p := Timing.P_lower (mark i)
    have a := Timing.amp_upper (mark i)
    have c : bootP (mark i) ^ k ≲[faint] P (mark i) ^ k := by
      apply Budget.Bound.pow
      unfold bootP
      price []
    refine (lin.mono ?_).add (quad.mono ?_)
    · simp only [pow_add]; price [p, c]
    · simp only [pow_add]; price [p, a]

end

/-- Assemble floor-level regularity. -/
public theorem provide
    [Stage] [RawKit] [Strip.Seed] [CargoOK] [Aurora]
    [Timing] [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky]
    [RunAPI] [AlignedAPI] [TieAPI] [TieTransferAPI] [GraphAPI] [JointAPI]
    [BandAPI] [MeterAPI] [BenchOK] [TowOK] :
    FloorAPI := by
  have h [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] : Manifest :=
    manifest CargoOn.v CargoOn.v_bar CargoOn.v_wall CargoOn.wide (fun _ => CargoOn.moot)
  exact {
    manifest := h
    representative := representative h }

end

/-- Recover the coarse u score strictly. -/
public theorem provideRestoreU [Aurora] [BenchOK] [FloorAPI] [Sparse] [Timing] :
    RestoreU where
  improve := BenchOK.strictU fun i => by
    have c : wnorm 1 (Wide i rawU) ≲[faint] fee i (D + 120) :=
      (FloorAPI.manifest.wideU i).ball.norm
    unfold priceU
    price [c, Timing.P_lower (mark i)]

end Deck

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Years.Deck.provideRestoreU
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Years.Deck.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
