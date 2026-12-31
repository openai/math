module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RJoined
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GlobalRBuildTransit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityShore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasNear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasMaps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.OK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRSignals
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalRTrimAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRFoldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarlyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas

/-!
# Path classification and clocks

V R2, on the individual pieces and on the gluings.
* Clocks strictly increasing on causal paths. Thus strong causality.
* No past escape in the middle or far piece; in the early,
  past escape only on the horizon, crossing all sufficiently negative
  t cuts. This uses the radial barriers and shield.
* Downward closure of the early core.
* An auxiliary height for AF to use in the no-trapping argument.
* Classification of future escape on the three-piece AF gluing:
  the tip or null infinity.

See `Rampart` (both constructions), `Corridor` (AF).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Topology

open Cyl

/-! ## Early paths -/

namespace EarlySlab

open Global.Q

variable {E : EarlySlab} {x y : X 4}

/-- Continuously blend between an inner and an outer clock, at
.45 ≤ r ≤ .46. Take the median of an inner, outer and transition
clock, then shift to center the seam at 0. Along any path each clock
is usable on a subinterval; the median selects a usable clock. In the trim:

* Inner value ≤ outer value everywhere.
* Transition clock (affine in r) is below both on r≤.45
  and above (or sharp) on r≥.46.
-/
def pulse (x : X 4) : ℝ :=
  max (-Real.exp (-x 0)) (min (Real.exp (μ x)) (1 + 300 * (rad x - 0.46))) - 1

theorem continuous_pulse : Continuous pulse :=
  ((Real.continuous_exp.comp (continuous_apply _).neg).neg.max
    ((Real.continuous_exp.comp continuous_μ).min (continuous_const.add
      (continuous_const.mul (continuous_rad.sub continuous_const))))).sub continuous_const

theorem pulse_ge (x : X 4) : -Real.exp (-x 0) - 1 ≤ pulse x :=
  sub_le_sub_right (le_max_left ..) _

theorem pulse_le (x : X 4) : pulse x ≤ Real.exp (μ x) - 1 :=
  sub_le_sub_right (max_le ((neg_nonpos.mpr (Real.exp_pos _).le).trans
    (Real.exp_pos _).le) (min_le_left ..)) _

theorem pulse_nonpos (hx : x ∈ E.trimSet) : pulse x ≤ 0 :=
  (pulse_le x).trans (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx.2.1))

theorem pulse_inner (hx : 0 ≤ x 0) (hr : rad x ≤ 0.45) :
    pulse x = -Real.exp (-x 0) - 1 := by
  unfold pulse
  rw [max_eq_left]
  refine (min_le_right ..).trans ?_
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  linarith only [this, hr]

theorem pulse_outer (hx : x ∈ E.trimSet) (hr : 0.46 ≤ rad x) :
    pulse x = Real.exp (μ x) - 1 := by
  unfold pulse
  rw [min_eq_left, max_eq_right]
  · exact (neg_nonpos.mpr (Real.exp_pos _).le).trans (Real.exp_pos _).le
  · exact (Real.exp_le_one_iff.mpr hx.2.1).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hr)))

theorem μ_le (x : X 4) : μ x ≤ t x - 0.47 :=
  Fold.height_le_left _ _

theorem time_seam (e : μ x = 0) : 0.47 ≤ t x :=
  sub_nonneg.mp (e.ge.trans (μ_le x))

theorem pulse_seam (hx : x ∈ E.trimSet) (e : μ x = 0) :
    pulse x = 0 := by
  have hr := (time_seam e).trans (sub_le_self _ hx.1)
  rw [pulse_outer hx (le_trans (by norm_num) hr), e, Real.exp_zero, sub_self]

private theorem clock {S : ST} (hs : S.Regular 1) {p q : S} {f : S → ℝ}
    (l : S.Le p q) (ne : p ≠ q)
    (h : ∀ z, S.Le p z → S.Le z q → S.TempoAt f z) :
    f p < f q := by
  have w : S.LeIn {z | S.TempoAt f z} p q := l.shrink fun z => h z
  exact w.strict hs (fun _ hz => hz) ne

namespace Regular

variable (h : E.Regular)
include h

theorem trim_zone : E.trimSet ⊆ zone := fun _ hx => (h.trim_sub hx).1

theorem back (l : E.trim.Le x y) {a : ℝ}
    (ha : a ∈ Icc 0.45 1) (hy : rad y ≤ a) : rad x ≤ a :=
  h.rad_barrier h.trim_regular.rOne h.trim_zone l ha hy

theorem over (l : E.trim.Le x y) (hx : 0.45 < rad x) : 0.45 < rad y :=
  lt_of_not_ge fun hy => hx.not_ge (h.back l ⟨le_rfl, by norm_num⟩ hy)

theorem τ_lt (l : E.trim.Le x y) (ne : x ≠ y) (hy : rad y ≤ 1) : x 0 < y 0 := by
  have r := h.trim_regular.rOne
  apply clock (f := (· 0)) r l ne
  intro z lx ly
  apply ST.tempoAt_of_time r lx.right_mem (contDiff_apply ℝ ℝ 0).contDiffAt
  rw [pd_head]
  exact (h.useAt (h.trim_zone lx.right_mem)).time_inner
    (h.back ly ⟨by norm_num, le_rfl⟩ hy)

theorem τ_le (l : E.trim.Le x y) (hy : rad y ≤ 1) : x 0 ≤ y 0 := by
  rcases eq_or_ne x y with rfl | n
  exacts [le_rfl, (h.τ_lt l n hy).le]

theorem μ_lt (l : E.trim.Le x y) (ne : x ≠ y) (hx : 0.45 < rad x) :
    μ x < μ y := by
  have r := h.trim_regular.rOne
  apply clock r l ne
  intro z lx _
  have hz := h.over lx hx
  exact ST.tempoAt_of_time r lx.right_mem
    (CAt.lower (μ_reg (lt_trans (by norm_num) hz)) le_top)
    (h.μ_time (h.trim_zone lx.right_mem) hz.le)

theorem r_lt (l : E.trim.Le x y) (ne : x ≠ y) (hx : 0.45 < rad x) (hy : rad y ≤ 1) :
    rad x < rad y := by
  have r := h.trim_regular.rOne
  apply clock r l ne
  intro z lx ly
  have hz := h.over lx hx
  exact ST.tempoAt_of_time r lx.right_mem (rad_cAt (lt_trans (by norm_num) hz))
    ((h.useAt (h.trim_zone lx.right_mem)).time_rad
      ⟨hz.le, h.back ly ⟨by norm_num, le_rfl⟩ hy⟩)

/-- Strict increase. If the final radius is below .46, use the
inner clock; when initial radius >.45 we can use all three clocks.
If final radius ≥.46 we land on the outer clock; initial clock
either compares by outer monotonicity or is in the inner range. -/
theorem pulse_lt (l : E.trim.Le x y) (ne : x ≠ y) :
    pulse x < pulse y := by
  rcases lt_or_ge (rad y) 0.46 with hy | hy
  · have by1 : rad y ≤ 1 := hy.le.trans (by norm_num)
    have τ := neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg (h.τ_lt l ne by1)))
    rcases le_or_gt (rad x) 0.45 with hx | hx
    · rw [pulse_inner l.left_mem.1 hx]
      exact (sub_lt_sub_right τ _).trans_le (pulse_ge _)
    · exact sub_lt_sub_right (max_lt_max τ (min_lt_min (Real.exp_lt_exp.mpr (h.μ_lt l ne hx))
        (by gcongr; exact h.r_lt l ne hx by1))) _
  · rw [pulse_outer l.right_mem hy]
    rcases le_or_gt (rad x) 0.45 with hx | hx
    · rw [pulse_inner l.left_mem.1 hx]
      exact sub_lt_sub_right ((neg_neg_of_pos (Real.exp_pos _)).trans (Real.exp_pos _)) _
    · exact (pulse_le _).trans_lt (sub_lt_sub_right (Real.exp_lt_exp.mpr (h.μ_lt l ne hx)) _)

theorem ascent_trim : E.trim.Ascent True E.trim.pts pulse where
  cont := continuous_pulse.continuousOn
  cmp := by
    intro x y l
    rcases eq_or_ne x y with rfl | n
    · exact ⟨le_rfl, fun _ _ => rfl⟩
    · exact ⟨(h.pulse_lt l n).le, fun _ e => ((h.pulse_lt l n).ne e).elim⟩

theorem strong_trim : E.trim.Strong :=
  h.ascent_trim.strong h.trim_regular.rOne h.trim_lc

theorem strip_in_trim : E.strip.OpenPiece E.trim 40 id := by
  refine ST.openPieceCoordIncl h.trim_thick ⟨E.strip_sub_trim, fun x hx => ?_⟩
  exact nhdsWithin_mono x h.trim_sub (h.strip_open.2 x hx)

private theorem strip_cone : E.strip.ConeEmb E.trim id :=
  h.strip_in_trim.coneEmb h.strip_regular.rOne h.trim_regular.rOne

theorem strong_strip : E.strip.Strong :=
  h.strip_cone.strong h.strip_regular.rOne h.trim_regular.rOne h.strong_trim

variable {I : Set ℝ} {w : ℝ → X 4}

/-- Past escape from strip implies past escape from trim:
a past limit in the trim would also belong to the strip,
by any nearby t barrier. -/
theorem strip_run (hw : E.strip.Run w I (botOf I)) : E.trim.Run w I (botOf I) := by
  have c : E.trim.Causal w I :=
    h.strip_cone.causal h.strip_regular.rOne h.trim_regular.rOne hw.causal
  have := botOf_neBot hw.ne
  obtain ⟨v, hv⟩ := hw.ne
  refine ⟨c, hw.ord, hw.ne, ?_⟩
  rintro ⟨p, hp, lim⟩
  apply hw.noEnd
  have hi : max 0.45 (t (w v)) < 0.46 :=
    max_lt (by norm_num) (hw.causal.maps hv).2.1
  refine ⟨p, ⟨hp.1, lt_of_le_of_lt ?_ hi, hp.2.2.2⟩, lim⟩
  refine le_of_tendsto (continuous_t.continuousAt.tendsto.comp lim) ?_
  filter_upwards [self_mem_botOf, eventually_le_botOf hv] with u hu huv
  refine le_of_not_gt fun hn => (le_max_right ..).not_gt ((c.le huv (hw.ord.out hu hv)).threshold
    continuous_t.continuousOn ?_ hn)
  intro z hz eq
  have hr : 0.45 ≤ rad z :=
    (le_max_left ..).trans (eq.ge.trans (sub_le_self _ hz.1))
  exact ST.tempoAt_of_time h.trim_regular.rOne hz
    ((t_reg (lt_of_lt_of_le (by norm_num) hr)).lower le_top)
    ((h.useAt (h.trim_zone hz)).time_t hr)

end Regular
end EarlySlab

theorem compact_cylinder {a b C : ℝ} {S : Set (X 4)} (hc : IsClosed S)
    (hb : ∀ x ∈ S, x 0 ∈ Icc a b ∧ rad x ≤ C) :
    IsCompact S := by
  have k := (isCompact_Icc (a := a) (b := b)).prod (isCompact_len_le 3 C)
  refine (k.image X.continuous_cons).of_isClosed_subset hc ?_
  exact fun x hx => ⟨(x 0, X.tail x), hb x hx, X.cons_tail _⟩

namespace EarlySlab.Regular

variable {E : EarlySlab} (h : E.Regular) {x y : X 4} {I : Set ℝ} {w : ℝ → X 4}
include h

theorem compact_trim (b : ℝ) : IsCompact {x ∈ E.trimSet | x 0 ≤ b} :=
  compact_cylinder
    (h.isClosed_trim.inter (isClosed_le (continuous_apply _) continuous_const))
    fun _ hx => ⟨⟨hx.1.1, hx.2⟩, (h.trim_zone hx.1).2.2.le⟩

theorem past_early (hw : E.trim.Run w I (botOf I)) (b : ℝ) :
    ∀ᶠ u in botOf I, t (w u) < b := by
  filter_upwards [self_mem_botOf,
    hw.avoids_bot h.strong_trim (fun _ k => k.1) (h.compact_trim (1.5-b))]
    with u hu hn
  by_contra! lt
  have hy := hw.causal.maps hu
  exact hn ⟨hy, le_sub_comm.mp (lt.trans (sub_le_sub_right (h.trim_zone hy).2.2.le _))⟩

theorem cuts (hw : E.trim.Run w I (botOf I)) :
    ∀ᶠ b in atBot, ∃ u ∈ I, t (w u) = b ∧ w u ∈ E.stripSet := by
  have := botOf_neBot hw.ne
  obtain ⟨v, hv⟩ := hw.ne
  filter_upwards [eventually_le_atBot (t (w v)), eventually_lt_atBot 0.46] with b hb hs
  obtain ⟨u, hu, lt⟩ := ((eventually_mem_set.mpr self_mem_botOf).and (h.past_early hw b)).exists
  obtain ⟨z, hz, e⟩ := hw.ord.isPreconnected.intermediate_value hu hv
    (continuous_t.comp_continuousOn hw.causal.cont) ⟨lt.le, hb⟩
  have hy := hw.causal.maps hz
  exact ⟨z, hz, e, hy.1, e.trans_lt hs, hy.2.2.2⟩

/-- Future escape in trim is always tip. τ tends to infinity by
compact escape. Any radius >.45 is impossible: from then on
μ nondecreasing, whereas t and thus μ tend to minus infinity. -/
theorem tip (hw : E.trim.Run w I (topOf I)) (b : ℝ) :
    ∀ᶠ u in topOf I, w u ∈ core ∧ b ≤ w u 0 := by
  have := topOf_neBot hw.ne
  have ev (a : ℝ) : ∀ᶠ u in topOf I, a ≤ w u 0 := by
    filter_upwards [self_mem_topOf, hw.avoids_top h.strong_trim
      (fun _ k => k.1) (h.compact_trim a)] with u hu hn
    exact le_of_not_gt fun lt => hn ⟨hw.causal.maps hu, lt.le⟩
  filter_upwards [self_mem_topOf, ev b] with u hu bound
  refine ⟨⟨(hw.causal.maps hu).1, ?_⟩, bound⟩
  by_contra! lt
  obtain ⟨v, hv, huv, bv⟩ := ((eventually_mem_set.mpr self_mem_topOf).and
    ((eventually_ge_topOf hu).and (ev (1.5 - μ (w u))))).exists
  have l : μ (w u) ≤ μ (w v) := by
    rcases eq_or_ne (w u) (w v) with e | n
    · rw [e]
    · exact (h.μ_lt (hw.causal.le huv (hw.ord.out hu hv)) n lt).le
  have m := μ_le (w v)
  unfold t at m
  linarith only [l, m, bv, (h.trim_zone (hw.causal.maps hv)).2.2]

end EarlySlab.Regular

/-- Monotonicity trick for a speed bound relative to time
and proportional to a positive function. Use on gap substitute
and on middle radius. -/
def weight (c σ : ℝ) (f : X 4 → ℝ) (x : X 4) := c * x 0 + σ * Real.log (f x)

private theorem weight_rule {x : X 4} {f : X 4 → ℝ} (c σ : ℝ)
    (hf : CAt 1 f x) (hp : 0 < f x) :
    CAt 1 (weight c σ f) x ∧
      ∀ v, -σ * fderiv ℝ f x v ≤ c * f x * v 0 →
        0 ≤ fderiv ℝ (weight c σ f) x v := by
  constructor
  · exact (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt).add
      (contDiffAt_const.mul (hf.log hp.ne'))
  · intro v bound
    have hh := ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).const_mul c).fun_add
      (((hf.diff le_rfl).hasFDerivAt.log hp.ne').const_mul σ)
    unfold weight
    rw [hh.fderiv]
    change 0 ≤ c * v 0 + σ * ((f x)⁻¹ * fderiv ℝ f x v)
    field_simp
    linarith only [bound]

namespace EarlySlab.Regular

variable {E : EarlySlab} (h : E.Regular) {I : Set ℝ} {w : ℝ → X 4}
include h

/-- Past escape in trim always in outer region:
a point with radius ≤1 gives a τ bound back and thus past
containment in compact. -/
private theorem past_outer (hw : E.trim.Run w I (botOf I)) {v : ℝ}
    (hv : v ∈ I) : 1 < rad (w v) := by
  have := botOf_neBot hw.ne
  by_contra! le
  obtain ⟨u, hu, huv, bad⟩ := ((eventually_mem_set.mpr self_mem_botOf).and
    ((eventually_le_botOf hv).and (hw.avoids_bot h.strong_trim (fun _ k => k.1)
      (h.compact_trim (w v 0))))).exists
  exact bad ⟨hw.causal.maps hu, h.τ_le (hw.causal.le huv (hw.ord.out hu hv)) le⟩

/-- No past escape strictly before horizon. In the outer region
`-c*t - log f` increases along paths, so t can't become arbitrarily
negative to the past. -/
theorem past_strict (hs : E.Shield) (hw : E.trim.Run w I (botOf I))
    (hp : ∀ u ∈ I, 0 < E.gap (w u)) : False := by
  obtain ⟨c, hc, f, hf⟩ := hs
  let m := weight (-c) (-1) f
  let g := m ∘ cross .inner
  have step (u : ℝ) (hu : u ∈ I) :
      f (cross .inner (w u)) ∈ Ioc 0 2 ∧ CAt 1 g (w u) ∧
        ∀ v, Future (E.g (w u)) (orient (w u)) v → 0 ≤ fderiv ℝ g (w u) v := by
    have hz := h.trim_zone (hw.causal.maps hu)
    have hr : 0.5 ≤ rad (w u) := (h.past_outer hw hu).le.trans' (by norm_num)
    have huse := h.useAt hz
    obtain ⟨ha, b, vel⟩ := hf _ (zone_outer hz hr)
      ((hp u hu).trans_eq (h.gap_cross (huse.radial hr)))
    obtain ⟨ha, rule⟩ := weight_rule (-c) (-1) ha b.1
    have cr := cross_cAt (s := .inner) (k := 1) (huse.radial hr).1
    refine ⟨b, ha.comp (w u) cr, ?_⟩
    intro v hv
    unfold g m
    rw [fderiv_comp _ (ha.diff le_rfl) (cr.diff le_rfl),
      ContinuousLinearMap.comp_apply, ← jac_mv]
    apply rule
    rw [neg_neg, one_mul]
    exact vel _ ((huse.future_outer hr v).mp hv)
  have mono := hw.causal.monotone_coord h.trim_regular.rOne hw.ord
    (fun u hu => (step u hu).2.1) (fun u hu => (step u hu).2.2)
  have := botOf_neBot hw.ne
  obtain ⟨v, hv⟩ := hw.ne
  obtain ⟨u, hu, huv, lt⟩ := ((eventually_mem_set.mpr self_mem_botOf).and
    ((eventually_le_botOf hv).and (h.past_early hw ((-g (w v) - Real.log 2) / c)))).exists
  have le : weight (-c) (-1) f (cross .inner (w u)) ≤ g (w v) := mono hu hv huv
  rw [weight, time_cross] at le
  have b := (step u hu).1
  linarith only [le, (lt_div_iff₀ hc).mp lt, Real.log_le_log b.1 b.2]

end EarlySlab.Regular

/-! ## Paths in cylindrical coordinates -/

namespace ST

variable {D D' : Set (X 4)} {G G' : X 4 → Mat 4} {τ τ' : X 4 → X 4}
  {w : ℝ → X 4} {I : Set ℝ}

theorem coord_ascent (hs : (coord D G).Regular 1) :
    (coord D G).Ascent True D (· 0) :=
  Ascent.of_tempo hs (continuous_apply _).continuousOn (fun _ => tempoAt_time hs)

private theorem Causal.enlarge (hw : (coord D G τ).Causal w I)
    (hs : (coord D G τ).Regular 1) (ht : (coord D' G' τ').Regular 1)
    (th : Thick D) (sub : D ⊆ D')
    (hf : ∀ x ∈ D, ∀ v, StableAttractors.Future (G x) (τ x) v → StableAttractors.Future (G' x) (τ' x) v) :
    (coord D' G' τ').Causal w I := by
  refine hw.map (S := coord D G τ) (T := coord D' G' τ') (f := id) hs ht ?_
  intro u hu
  have hx := hw.maps hu
  have e : (coord D G τ).diff (coord D' G' τ').toAtlas id (w u) = Mat.one _ :=
    (Atlas.diff_euclid hx (sub hx)).trans (eJac_id th hx)
  refine ⟨(Atlas.map_euclid.mpr ⟨sub, cNear_id⟩).mapAt hx, ?_, ?_⟩
  · rw [e, Mat.det_one]
    exact one_ne_zero
  · intro v hv
    rw [e, Mat.one_mv]
    exact hf _ hx _ hv

private theorem cap {a b : ℝ}
    (cl : IsClosed D) (bd : ∀ x ∈ D, x 0 ∈ Icc a b) (C : ℝ) :
    IsCompact {x ∈ D | rad x ≤ C} :=
  compact_cylinder (cl.inter (isClosed_le continuous_rad continuous_const))
    fun _ hx => ⟨bd _ hx.1, hx.2⟩

private theorem Causal.end_bot {a b C : ℝ} (hw : (coord D G τ).Causal w I)
    (hs : (coord D G τ).Strong) (cl : IsClosed D) (bd : ∀ x ∈ D, x 0 ∈ Icc a b)
    (ho : I.OrdConnected) (hn : I.Nonempty)
    (hb : ∀ᶠ u in botOf I, rad (w u) ≤ C) :
    (coord D G τ).Ends w (botOf I) := by
  have := botOf_neBot hn
  apply hs.ends_bot hw ho self_mem_botOf (fun _ => eventually_le_botOf)
    (fun _ h => h.1) (cap cl bd C)
  apply Eventually.frequently
  filter_upwards [self_mem_botOf, hb] with u hu b using ⟨hw.maps hu, b⟩

private theorem Causal.end_top {a b C : ℝ} (hw : (coord D G τ).Causal w I)
    (hs : (coord D G τ).Strong) (cl : IsClosed D) (bd : ∀ x ∈ D, x 0 ∈ Icc a b)
    (ho : I.OrdConnected) (hn : I.Nonempty)
    (hb : ∀ᶠ u in topOf I, rad (w u) ≤ C) :
    (coord D G τ).Ends w (topOf I) := by
  have := topOf_neBot hn
  apply hs.ends_top hw ho self_mem_topOf (fun _ => eventually_ge_topOf)
    (fun _ h => h.1) (cap cl bd C)
  apply Eventually.frequently
  filter_upwards [self_mem_topOf, hb] with u hu b using ⟨hw.maps hu, b⟩

end ST

/-! ## Middle paths -/

namespace Global

variable {F : Far} {M : Middle} {d : ℝ} {B : Set (X 3)} {I : Set ℝ}
  {w : ℝ → X 4} {x y : X 4}

/-- Either of the bands for the gluing. -/
def Sheet (d : ℝ) (B : Set (X 3)) : Prop := B = preBand ∨ B = wideBand d

theorem Sheet.nice (hb : Sheet d B) (hd : 0 < d) : NiceBand d B := by
  rcases hb with rfl | rfl
  exacts [niceBand_pre hd, niceBand_wide d]

namespace Middle.OK

private theorem dom_closed : IsClosed (domain d) :=
  (isClosed_Icc.preimage (continuous_apply _)).inter
    (isClosed_le continuous_const continuous_rad)

private theorem pos (hd : d < 1) (hx : x ∈ domain d) :
    0 < rad x := (sub_pos.mpr hd).trans_le hx.2

variable (h : M.OK d)
include h

theorem costs (hd : d < 1) (hb : NiceBand d B) :
    ∃ C > (0 : ℝ), ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (M.world B).Ascent False (region B) (weight C σ rad) := by
  obtain ⟨C, hC, s⟩ := h.speed
  refine ⟨C, hC, fun σ hσ => ?_⟩
  have rule (x) (hx : x ∈ region B) :=
    let p := pos hd (hb.mid_domain hx)
    weight_rule C σ (rad_cAt p) p
  constructor
  · exact fun x hx => (rule x hx).1.continuousAt.continuousWithinAt
  · rintro x y ⟨v, hv, _, rfl, rfl⟩
    refine ⟨?_, False.elim⟩
    have mono := hv.monotone_coord (h.regular hb).rOne ordConnected_Icc
      (fun _ ht => (rule _ (hv.maps ht)).1) (by
        intro t ht z hz
        apply (rule _ (hv.maps ht)).2
        obtain ⟨a, b⟩ := abs_le.mp (s _ (hb.mid_domain (hv.maps ht)) z hz)
        rcases hσ with rfl | rfl <;> linarith only [a, b])
    exact mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

/-- Bounded travel in log radius. -/
private theorem drift (hd : d < 1) (hb : NiceBand d B) :
    ∃ R : X 4 → ℝ, ∀ x y, (M.world B).Le x y →
      rad x ≤ R y ∧ rad y ≤ R x := by
  obtain ⟨C, hC, w⟩ := h.costs hd hb
  refine ⟨fun x => Real.exp (Real.log (rad x) + C), ?_⟩
  intro x y l
  have bd : C * y 0 - C * x 0 ≤ C := by
    rw [← mul_sub]
    exact mul_le_of_le_one_right hC.le ((sub_le_self _ l.left_mem.1.1).trans l.right_mem.1.2)
  constructor
  · rw [← Real.log_le_iff_le_exp (pos hd (hb.mid_domain l.left_mem))]
    have := ((w _ (.inl rfl)).cmp l).1
    unfold weight at this
    linarith only [this, bd]
  · rw [← Real.log_le_iff_le_exp (pos hd (hb.mid_domain l.right_mem))]
    have := ((w _ (.inr rfl)).cmp l).1
    unfold weight at this
    linarith only [this, bd]

private theorem strong (hb : NiceBand d B) : (M.world B).Strong :=
  let r := (h.regular hb).rOne
  (ST.coord_ascent r).strong r (M.lc hb)

/-- No future escape in the principal middle piece.
Bounded log-radius drift, so path remains in compact. -/
theorem future (hd : d ∈ Ioo 0 1)
    (hw : (M.world preBand).Run w I (topOf I)) : False := by
  obtain ⟨u, hu⟩ := hw.ne
  have hb := niceBand_pre hd.1
  obtain ⟨R, hr⟩ := h.drift hd.2 hb
  have cl : IsClosed (region preBand) := (isClosed_Icc.preimage (continuous_apply _)).inter
    (isClosed_le continuous_const continuous_rad)
  refine hw.noEnd (hw.causal.end_top (h.strong hb) cl (fun _ hx => hx.1)
    hw.ord hw.ne (C := R (w u)) ?_)
  filter_upwards [self_mem_topOf, eventually_ge_topOf hu] with v hv huv
  exact (hr _ _ (hw.causal.le huv (hw.ord.out hu hv))).2

/-- No past escape in either middle region. First get past
endpoint in closure as before by bounded drift. At the omitted
temporary boundary we'd have temporal negative radius; thus on a
past tail, and passing to limit we could not enter the region. -/
theorem past (hd : d ∈ Ioo 0 1) (sheet : Sheet d B)
    (hw : (M.world B).Run w I (botOf I)) : False := by
  obtain ⟨u, hu⟩ := hw.ne
  have := botOf_neBot hw.ne
  have hb := sheet.nice hd.1
  obtain ⟨R, hr⟩ := h.drift hd.2 hb
  have b : ∀ᶠ v in botOf I, rad (w v) ≤ R (w u) := by
    filter_upwards [self_mem_botOf, eventually_le_botOf hu] with v hv hvu
    exact (hr _ _ (hw.causal.le hvu (hw.ord.out hv hu))).1
  have r := (h.regular (niceBand_closed d)).rOne
  have c := hw.causal.enlarge (h.regular hb).rOne r hb.mid_thick hb.mid_domain (by simp)
  obtain ⟨p, hp, e⟩ := c.end_bot (h.strong (niceBand_closed d)) dom_closed
    (fun _ hx => hx.1) hw.ord hw.ne b
  apply hw.noEnd
  refine ⟨p, ⟨hp.1, ?_⟩, e⟩
  have lim := continuous_rad.continuousAt.tendsto.comp e
  rcases sheet with rfl | rfl
  · exact ge_of_tendsto lim (by
      filter_upwards [self_mem_botOf] with v hv using (hw.causal.maps hv).2)
  change 1 - d < rad p
  by_contra! n
  have ht := ST.tempoAt_of_time (f := fun x => -rad x) r hp
    (rad_cAt (pos hd.2 hp)).neg
    (by simp only [pd_neg]; exact h.out p hp (n.antisymm hp.2))
  have loc := (tendsto_nhdsWithin_iff.mpr ⟨e, by
    filter_upwards [self_mem_botOf] using @c.maps⟩).eventually (ht.eventually r hp)
  obtain ⟨t, ht, tem⟩ := (eventually_botOf hw.ne).mp loc
  have ge : rad (w t) ≤ rad p := ge_of_tendsto lim (by
    filter_upwards [self_mem_botOf, eventually_le_botOf ht] with v hv hvt
    have sub := hw.ord.out hv ht
    exact neg_le_neg_iff.mp ((c.leIn hvt sub
      (D := {x | _}) (fun _ hz => tem _ (sub hz) hz.2)).tempo (fun _ ht => ht)))
  exact (show 1-d < rad (w t) from (hw.causal.maps ht).2).not_ge (ge.trans n)

end Middle.OK

/-! ## Far paths -/

namespace Far.OK

variable (h : F.OK d)
include h

private theorem shore_map (hb : NiceBand d B) (hw : (F.world B).Causal w I) :
    (F.shore d).Causal w I :=
  hw.enlarge (h.regular hb).rOne h.shore_reg (hb.far_thick _) hb.far_domain fun _ hx _ =>
    (h.future_iff (hb.far_domain hx) hx.1.2 _).mp

theorem shrinks (hb : NiceBand d B) (l : (F.world B).Le x y) :
    rad y ≤ rad x := by
  obtain ⟨w, c, _, rfl, rfl⟩ := l
  exact neg_le_neg_iff.mp (h.shore_ret ((h.shore_map hb c).le zero_le_one Subset.rfl))

/-- Future escape in far piece goes to Scri. -/
theorem future (hw : (F.world preBand).Run w I (topOf I)) :
    ∃ p, 1 ≤ rad p ∧ p 0 = 0 ∧ Tendsto w (topOf I) (𝓝 p) := by
  have := topOf_neBot hw.ne
  obtain ⟨p, hp, e⟩ := h.shore_ends (h.shore_map (niceBand_pre h.d_pos) hw.causal) hw.ord hw.ne
  have r : 1 ≤ rad p := ge_of_tendsto (continuous_rad.continuousAt.tendsto.comp e) (by
    filter_upwards [self_mem_topOf] with u hu using (hw.causal.maps hu).2)
  exact ⟨p, r, hp.2.1.eq_of_not_lt (fun n => hw.noEnd ⟨p, ⟨⟨hp.1, n⟩, r⟩, e⟩), e⟩

/-- No past escape in either far piece. In the compactification
uncY stays bounded below to the past, so rad remains bounded,
giving past endpoint in closure. Neither Scri nor temporary boundary
can be reached to past for monotonicity reasons. -/
theorem past (sheet : Sheet d B) (hw : (F.world B).Run w I (botOf I)) : False := by
  have := botOf_neBot hw.ne
  obtain ⟨u, hu⟩ := hw.ne
  have m := hw.causal.maps hu
  have c := h.shore_map (sheet.nice h.d_pos) hw.causal
  have ev : ∀ᶠ v in botOf I, (F.shore d).Le (w v) (w u) := by
    filter_upwards [self_mem_botOf, eventually_le_botOf hu] with v hv hvu
    exact c.le hvu (hw.ord.out hv hu)
  have bd : ∀ᶠ v in botOf I, rad (w v) ≤ F.gate / uncY (w u) := by
    filter_upwards [ev] with v l
    have hy : 0 < uncY (w u) :=
      div_pos_of_neg_of_neg m.1.2 (h.ret_neg l.right_mem)
    have hx := h.ret_neg l.left_mem
    rw [le_div_iff₀ hy]
    refine (mul_le_mul_of_nonneg_left (h.shore_uncY l) (len_nonneg _)).trans ?_
    rw [← neg_le_neg_iff, ← neg_mul, ← ret, Opt.ret_mul hx]
    exact l.left_mem.1
  obtain ⟨p, hp, e⟩ := c.end_bot h.shore_strong (F.closed_domain d)
    (fun _ hx => ⟨hx.1, hx.2.1⟩) hw.ord hw.ne bd
  have t := le_of_tendsto ((continuous_apply _).continuousAt.tendsto.comp e)
    (ev.mono fun _ => h.shore_time)
  have r : rad (w u) ≤ rad p := ge_of_tendsto (continuous_rad.continuousAt.tendsto.comp e)
    (ev.mono fun _ l => neg_le_neg_iff.mp (h.shore_ret l))
  refine hw.noEnd ⟨p, ⟨⟨hp.1, t.trans_lt m.1.2⟩, ?_⟩, e⟩
  rcases sheet with rfl | rfl
  · exact le_trans m.2 r
  · exact lt_of_lt_of_le m.2 r

end Far.OK
end Global

namespace Global

/-! ## Paths at the gate -/

variable {J : ℕ} {P : Pieces} {B : Set (X 3)}
  {W : ST} {m n : X 4 → W}
  {I : Set ℝ}

/-- The Gate coordinates interface in either Corridor or MF. -/
structure Lock (P : Pieces) (J : ℕ) (B : Set (X 3)) (W : ST)
    (m n : X 4 → W) : Prop extends AtGate P B W m n where
  sound : P.Sound J
  sheet : Sheet P.d B
  reg : W.Regular 1

theorem Pieces.Sound.pre (h : P.Sound J) : NiceBand P.d preBand :=
  niceBand_pre h.far.d_pos

namespace Lock

local notation "U" => m '' Middle.region B ∪ n '' P.far.region B

variable (h : Lock P J B W m n)
include h

theorem nice : NiceBand P.d B := h.sheet.nice h.sound.far.d_pos

theorem ml : (P.mid.world B).Regular 1 :=
  (h.sound.mid.regular h.nice).rOne

theorem nr : (P.far.world B).Regular 1 :=
  (h.sound.far.regular h.nice).rOne

theorem peel : W.Peel (m '' Middle.region B) (n '' P.far.region B) := by
  refine (ST.coord_ascent h.ml).cut h.ml h.reg h.left h.right.relClosed
    (fun _ hx => hx.1.2) ?_
  rintro x hx ⟨y, hy, e⟩
  obtain ⟨_, _, rfl, _⟩ := (h.overlap x hx y hy).mp e.symm
  rfl

theorem closed : RelClosed W.pts U :=
  h.peel.left.union h.peel.right

private theorem paste {f g : X 4 → ℝ} {A : Prop}
    (hf : (P.mid.world B).Ascent A (Middle.region B) f)
    (hg : (P.far.world B).Ascent A (P.far.region B) g)
    (e : ∀ x, f (X.cons 1 x) = g (X.cons (-P.far.gate) x)) :
    ∃ u, W.Ascent A U u ∧ (∀ x ∈ Middle.region B, u (m x) = f x) ∧
      ∀ x ∈ P.far.region B, u (n x) = g x := by
  obtain ⟨k, hk, ek⟩ := hg.image h.right.toIsoEmb h.nr h.reg
  obtain ⟨u, hu, el, er⟩ := hf.attach h.ml h.reg h.left h.peel hk (by
    rintro x hx ⟨y, hy, r⟩
    rw [← r, ek y hy]
    obtain ⟨z, _, rfl, rfl⟩ := (h.overlap x hx y hy).mp r.symm
    exact e z)
  exact ⟨u, hu, el, fun x hx => (er ⟨x, hx, rfl⟩).trans (ek x hx)⟩

theorem clock : ∃ u, W.Ascent True U u ∧ ∀ x ∈ Middle.region B, u (m x) = x 0 := by
  obtain ⟨u, a, b, _⟩ := h.paste (ST.coord_ascent h.ml)
    ((ST.coord_ascent h.nr).offset (P.far.gate + 1)) (fun x => by
      simp only [X.cons_zero, neg_add_cancel_left])
  exact ⟨u, a, b⟩

/-- A non-strict secondary clock: `C*λ - log r` in middle,
`C - log r` in far (here r is radius in each piece). -/
theorem altitude : ∃ C u, W.Ascent False U u ∧
    ∀ x ∈ P.far.region B, u (n x) = C - Real.log (rad x) := by
  obtain ⟨C, _, mid⟩ := h.sound.mid.costs h.sound.far.d_lt h.nice
  have pos (x) (hx : x ∈ P.far.region B) : 0 < rad x :=
    (sub_pos.mpr h.sound.far.d_lt).trans_le (h.nice.lower hx.2)
  have far : (P.far.world B).Ascent False (P.far.region B) (fun x => C - Real.log (rad x)) :=
    ⟨continuousOn_const.sub (continuous_rad.continuousOn.log (fun _ hx => (pos _ hx).ne')),
      fun _ _ l => ⟨sub_le_sub_left (Real.log_le_log (pos _ l.right_mem)
        (h.sound.far.shrinks h.nice l)) _, False.elim⟩⟩
  obtain ⟨u, a, _, b⟩ := h.paste (mid _ (.inr rfl)) far
    (fun x => by simp [weight, rad, sub_eq_add_neg])
  exact ⟨C, u, a, b⟩

/-- No past escape confined to these two pieces. Indeed, one
of them would have to contain a past tail. -/
theorem past {w : ℝ → W} (hw : W.Run w I (botOf I)) (hs : MapsTo w I U) :
    False := by
  rcases h.peel.past_tail hw.causal hw.ord hs with hl | hr
  · obtain ⟨_, _, r, _, k⟩ := hw.shrink_bot hl
    obtain ⟨_, path, _⟩ := r.lift self_mem_botOf h.left.toIsoEmb h.ml h.reg (fun _ => k _)
    exact h.sound.mid.past ⟨h.sound.far.d_pos, h.sound.far.d_lt⟩ h.sheet path
  · obtain ⟨_, _, r, _, k⟩ := hw.shrink_bot hr
    obtain ⟨_, path, _⟩ := r.lift self_mem_botOf h.right.toIsoEmb h.nr h.reg (fun _ => k _)
    exact h.sound.far.past h.sheet path

theorem future {w : ℝ → W} (hw : W.Run w I (topOf I)) (hs : MapsTo w I U)
    (hb : B = preBand) :
    ∀ᶠ u in topOf I, w u ∈ n '' P.far.region B := by
  subst B
  rcases h.peel.future_tail hw.causal hw.ord hs with hl | hr
  · obtain ⟨_, _, r, _, k⟩ := hw.shrink_top hl
    obtain ⟨_, path, _⟩ := r.lift self_mem_topOf h.left.toIsoEmb h.ml h.reg (fun _ => k _)
    exact (h.sound.mid.future ⟨h.sound.far.d_pos, h.sound.far.d_lt⟩ path).elim
  · exact hr

theorem onward {x : X 4} {q : W} (hx : x ∈ P.far.region B) (l : W.LeIn U (n x) q) :
    ∃ y ∈ P.far.region B, n y = q ∧ x 0 ≤ y 0 := by
  have path := h.peel.path_right ⟨x, hx, rfl⟩ l
  obtain ⟨y, hy, rfl⟩ := path.right_mem
  exact ⟨y, hy, rfl, ((ST.coord_ascent h.nr).cmp
    (((h.right.coneEmb h.nr h.reg).leIn h.nr h.reg Subset.rfl hx hy).mp path)).1⟩

end Lock

theorem MF.Sound.based {G : MF P} (h : G.Sound) (s : P.Sound J) :
    G.world.Based := by
  have lock : Lock P J P.band G.world G.mid G.far := ⟨h.gate, s, .inr rfl, h.reg.rOne⟩
  intro w hw
  rw [← botOf_Iic 0]
  by_contra n
  exact lock.past (I := Iic 0) ⟨hw, ordConnected_Iic, ⟨0, mem_Iic.mpr le_rfl⟩, n⟩
    (fun _ ht => h.cover.ge (hw.maps ht))

/-- A relatively open subset chunk disjoint from the other piece. -/
theorem open_off {S : ST} {i : S → W} (hi : S.ClosedPiece W 40 i)
    {A : Set S} {D : Set W}
    (cl : RelClosed W.pts D) (cover : W.pts ⊆ i '' S.pts ∪ D)
    (ha : RelOpen S.pts A) (dis : ∀ x ∈ A, i x ∉ D) :
    RelOpen W.pts (i '' A) := by
  have o := hi.emb.relEmbedding.image_relOpen ha
  have sub := o.1.trans hi.relClosed.1
  refine ⟨sub, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h : i x ∈ i '' A := ⟨x, hx, rfl⟩
  have k : i '' S.pts ∈ 𝓝[W.pts] (i x) := by
    filter_upwards [cl.relOpen_diff.2 _ ⟨sub h, dis x hx⟩]
      with y hy using (cover hy.1).resolve_right hy.2
  exact (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr k)) (o.2 _ h)

open EarlySlab

/-! ## Before placement -/

/-- Both assemblies. Common strip; core closed and past absorbing;
past escapes must meet the edge, and cross every sufficiently early
t cut. -/
structure Rampart (E : EarlySlab) (W : ST) (foot edge : Set W) (start : X 4 → W) : Prop where
  strong : W.Strong
  piece : E.strip.OpenPiece W 40 start
  foot_test : ∀ x ∈ E.stripSet, start x ∈ foot ↔ x 0 = 0
  edge_test : ∀ x ∈ E.stripSet, start x ∈ edge ↔ x ∈ E.edge
  core_closed : RelClosed W.pts (start '' core)
  core_down : ∀ {p : W} {y}, y ∈ core → W.Le p (start y) →
    ∃ x ∈ core, start x = p ∧ x 0 ≤ y 0
  past : ∀ {I : Set ℝ} {w : ℝ → W}, W.Run w I (botOf I) →
    (∃ u ∈ I, w u ∈ edge) ∧ ∀ᶠ b in atBot,
      ∃ u ∈ I, ∃ x ∈ E.stripSet, t x = b ∧ start x = w u

theorem closed_core : IsClosed core :=
  (isClosed_le continuous_const (continuous_apply _)).inter
    (isClosed_le continuous_rad continuous_const)

theorem core_strip {E : EarlySlab} (h : E.Regular) :
    core ⊆ E.stripSet :=
  h.core_sub_domain.trans E.domain_sub_strip

theorem trim_past {E : EarlySlab} (h : E.Regular) (hs : E.Shield)
    {w : ℝ → X 4} (hw : E.trim.Run w I (botOf I)) :
    ∃ u ∈ I, E.gap (w u) = 0 := by
  by_contra! hn
  exact h.past_strict hs hw fun u hu =>
    lt_of_le_of_ne (hw.causal.maps hu).2.2.2 (hn u hu).symm

/-- Local case: the strip itself is a rampart. -/
theorem strip_rampart {E : EarlySlab} (h : E.Regular) (hs : E.Shield) :
    Rampart E E.strip (X.cons 0 '' disc) E.edge id where
  strong := h.strong_strip
  piece := h.strip_regular.openPiece_id (by decide)
  foot_test x hx := by
    constructor
    · rintro ⟨_, _, e⟩
      exact (congrArg (· 0) e.symm)
    · intro g
      have e : X.cons 0 (X.tail x) = x := g ▸ X.cons_tail x
      exact ⟨X.tail x, h.strip_initial.mp (e.symm ▸ hx), e⟩
  edge_test _ _ := Iff.rfl
  core_closed := by
    rw [image_id]
    exact relClosed_of_closed closed_core (core_strip h)
  core_down hy l := by
    refine ⟨_, h.core_of_le l hy, rfl, h.τ_le ?_ (hy.2.trans (by norm_num))⟩
    exact h.strip_cone.le h.strip_regular.rOne h.trim_regular.rOne l
  past hw := by
    have p := h.strip_run hw
    obtain ⟨u, hu, g⟩ := trim_past h hs p
    have k := hw.causal.maps hu
    refine ⟨⟨u, hu, k.1, k.2.1, g⟩, ?_⟩
    filter_upwards [h.cuts p] with b hb
    obtain ⟨v, hv, e, m⟩ := hb
    exact ⟨v, hv, _, m, e, rfl⟩

/-! ## Paths through the AF gluing -/

structure Corridor (P : Pieces) (J : ℕ) (G : Joined P) (v : CData (X 3)) : Prop
    extends G.Sound v where
  source : P.Sound J

namespace Corridor

variable {G : Joined P} {v : CData (X 3)} (h : Corridor P J G v)

local notation "R" => G.midPart ∪ G.farPart

include h

theorem lock : Lock P J preBand G.world G.mid G.far :=
  ⟨h.gate, h.source, .inl rfl, h.reg.rOne⟩

theorem e : P.early.Regular := h.source.early.toRegular

private theorem r : P.early.trim.Regular 1 := h.e.trim_regular.rOne

private theorem meets {x : X 4} (hx : x ∈ P.early.trimSet) (hr : G.early x ∈ R) :
    μ x = 0 ∧ ∃ y ∈ Middle.region preBand, G.early x = G.mid y ∧ y 0 = 0 := by
  obtain ⟨y, hy, eq⟩ := hr.resolve_right
    (Set.disjoint_left.mp h.disjoint ⟨x, hx, rfl⟩)
  obtain ⟨z, hz, f, rfl⟩ := (h.fold _ hx _ hy).mp eq.symm
  exact ⟨(h.e.mem_seam_iff.mp ⟨z, hz, f⟩).2, _, hy, eq.symm, rfl⟩

theorem peel : G.world.Peel G.earlyPart R :=
  h.e.ascent_trim.cut h.r h.reg.rOne h.early h.lock.closed
    (fun _ => pulse_nonpos) fun _ hx hr => pulse_seam hx (h.meets hx hr).1

/-- Continuous strict clock across all three pieces. -/
theorem strong : G.world.Strong := by
  obtain ⟨u, hc, eq⟩ := h.lock.clock
  obtain ⟨_, a, -⟩ := h.e.ascent_trim.attach h.r h.reg.rOne h.early h.peel hc
    (by
      intro x hx hr
      obtain ⟨m, y, hy, f, b⟩ := h.meets hx hr
      rw [f, eq y hy, pulse_seam hx m, b])
  change G.world.Ascent _ (G.earlyPart ∪ R) _ at a
  rw [h.cover] at a
  exact a.strong h.reg.rOne (h.panel.lc h.reg)

private theorem compact_cross : IsCompact (G.earlyPart ∩ R) := by
  let K := G.early '' (Q.Fold.early '' P.early.seam)
  have cp : IsCompact K := (h.e.compact_seam.image_of_continuousOn h.e.seam_emb.cont)
    |>.image_of_continuousOn (h.early.reg.cont.mono h.e.seam_emb.maps.image_subset)
  have cl := h.peel.left.inter h.peel.right
  have k : K ⊆ G.world.pts := image_subset_iff.mpr
    (h.e.seam_emb.maps.image_subset.trans h.early.reg.maps)
  have sub : G.earlyPart ∩ R ⊆ K := by
    rintro _ ⟨⟨x, hx, rfl⟩, hr⟩
    exact ⟨x, h.e.mem_seam_iff.mpr ⟨hx, (h.meets hx hr).1⟩, rfl⟩
  exact (cl.mono k sub).isCompact cp

/-- Bound ret from compact by extending altitude. Clip above
to make it constant on the compact seam and then give this constant
to the early piece. -/
theorem height {K} (cp : IsCompact K) (sub : K ⊆ G.world.pts) :
    ∃ c, ∀ p ∈ K, ∀ x ∈ P.far.region preBand, G.world.Le p (G.far x) → c ≤ ret x := by
  obtain ⟨C, u, a, eq⟩ := h.lock.altitude
  obtain ⟨b, hb⟩ := h.compact_cross.bddBelow_image (a.cont.mono inter_subset_right)
  obtain ⟨f, hf, _, e⟩ := (ST.Ascent.const b).paste h.peel (a.clip b)
    (fun _ hx => (min_eq_left (hb ⟨_, hx, rfl⟩)).symm)
  rw [h.cover] at hf
  obtain ⟨d, hd⟩ := cp.bddBelow_image (hf.cont.mono sub)
  refine ⟨-Real.exp (C-d), ?_⟩
  intro p hp x hx l
  have le : d ≤ f (G.far x) := (hd ⟨p, hp, rfl⟩).trans (hf.cmp l).1
  rw [e (.inr ⟨x, hx, rfl⟩)] at le
  have m := (le_min_iff.mp le).2
  rw [eq x hx] at m
  have pos : 0 < rad x := zero_lt_one.trans_le hx.2
  exact neg_le_neg ((Real.log_le_iff_le_exp pos).mp (by linarith only [m]))

private theorem area {x : X 4} (hx : x ∈ P.early.stripSet) : G.early x ∉ R := by
  intro hr
  exact hx.2.1.not_ge (le_trans (by norm_num)
    (time_seam (h.meets (P.early.strip_sub_trim hx) hr).1))

theorem spread {p q} (l : G.world.Le p q) : G.world.LeIn (G.earlyPart ∪ R) p q := by
  rwa [h.cover]

theorem onward {q} {x : X 4} (hx : x ∈ P.far.region preBand)
    (l : G.world.Le (G.far x) q) :
    ∃ y ∈ P.far.region preBand, G.far y = q ∧ x 0 ≤ y 0 :=
  h.lock.onward hx (h.peel.path_right (.inr ⟨x, hx, rfl⟩) (h.spread l))

theorem rampart : Rampart P.early G.world G.foot G.edge G.early where
  strong := h.strong
  piece := by
    have p := h.e.strip_in_trim
    refine ⟨h.early.toPiece.comp p.toPiece h.e.strip_regular h.e.trim_regular h.reg (by decide),
      open_off h.early h.peel.right h.cover.ge ?_ (fun _ => h.area)⟩
    simpa only [image_id] using p.relOpen
  foot_test _ hx := h.early_foot _ (P.early.strip_sub_trim hx)
  edge_test x hx := by
    rw [h.early_edge _ (P.early.strip_sub_trim hx)]
    exact ⟨fun m => ⟨hx.1, hx.2.1, m⟩, fun m => m.2.2⟩
  core_closed := h.early.relClosed.trans
    (h.early.emb.relEmbedding.image_relClosed (relClosed_of_closed closed_core
      ((core_strip h.e).trans P.early.strip_sub_trim)))
  core_down hy l := by
    have sy := core_strip h.e hy
    have path := h.peel.path_left (h.area sy) (h.spread l)
    obtain ⟨x, hx, rfl⟩ := path.left_mem
    have k := ((h.early.coneEmb h.r h.reg.rOne).leIn h.r h.reg.rOne
      Subset.rfl hx (P.early.strip_sub_trim sy)).mp path
    exact ⟨x, ⟨hx.1, h.e.back k ⟨le_rfl, by norm_num⟩ hy.2⟩, rfl,
      h.e.τ_le k (hy.2.trans (by norm_num))⟩
  past hw := by
    rcases h.peel.past_tail hw.causal hw.ord
      (fun _ hu => h.cover.ge (hw.causal.maps hu)) with hl | hr
    · obtain ⟨_, s, k, _, m⟩ := hw.shrink_bot hl
      obtain ⟨x, path, e⟩ := k.lift self_mem_botOf h.early.toIsoEmb h.r h.reg.rOne
        (fun u => m u)
      obtain ⟨u, hu, g⟩ := trim_past h.e h.source.early.shield path
      refine ⟨⟨u, s hu, e hu ▸ (h.early_edge _ (path.causal.maps hu)).mpr g⟩, ?_⟩
      filter_upwards [h.e.cuts path] with b hb
      obtain ⟨z, hz, f, q⟩ := hb
      exact ⟨z, s hz, _, q, f, e hz⟩
    · obtain ⟨_, _, k, _, m⟩ := hw.shrink_bot hr
      exact (h.lock.past k (fun u => m u)).elim

variable {w : ℝ → G.world}

/-- Either towards the tip, or eventually in the far piece. -/
theorem future (hw : G.world.Run w I (topOf I)) :
    (∀ b, ∀ᶠ u in topOf I, ∃ x ∈ core, b ≤ x 0 ∧ G.early x = w u) ∨
    ∀ᶠ u in topOf I, w u ∈ G.farPart := by
  rcases h.peel.future_tail hw.causal hw.ord
    (fun _ hu => h.cover.ge (hw.causal.maps hu)) with hl | hr
  · obtain ⟨_, _, k, f, m⟩ := hw.shrink_top hl
    obtain ⟨x, path, e⟩ := k.lift self_mem_topOf h.early.toIsoEmb h.r h.reg.rOne
      (fun u => m u)
    left
    intro b
    rw [← f]
    filter_upwards [self_mem_topOf, h.e.tip path b] with u hu t
    exact ⟨x u, t.1, t.2, e hu⟩
  · obtain ⟨_, _, k, f, m⟩ := hw.shrink_top hr
    right
    rw [← f]
    exact h.lock.future k (fun u => m u) rfl

end Corridor

theorem AtGate.far_off (h : AtGate P B W m n) {x : X 4}
    (hx : x ∈ P.far.region B) (ht : -P.far.gate < x 0) :
    n x ∉ m '' Middle.region B := by
  rintro ⟨y, hy, e⟩
  obtain ⟨_, _, _, rfl⟩ := (h.overlap y hy x hx).mp e
  exact ht.ne rfl

end Global

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
