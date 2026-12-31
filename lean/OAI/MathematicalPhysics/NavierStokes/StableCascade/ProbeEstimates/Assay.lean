module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Coverage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Visits

/-!
# Deals from probes on a route

The assay response at a mooring. For bright deals the `Ticketed`
combines the through-mark, graph-pin requirement for the low
weather and a late wind criterion. Repeatedly we put feed prices into
the weather, charge the writing wave and read off a matching activation
wake. In the cheap-wind case, no late gust is needed.

Quietness and the through-dry test are separate, using the emit windows,
extinction of the relevant instant-price inputs, and causality. For
ash, writing is retired and post-writing weather blank; only the
era fee up to retirement matters.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ProbeEstimates

open Set Filter Topology
open scoped FastVector ContDiff

open Analysis.AsymptoticField Activation PortObservation Tests
open FrameRegistration (stepFee Tm)
open scoped FastCol

open AssayBounds
open RegularStages (Trigger)

open FrameRegistration (Fields FieldsAt Feed lookFeed resize)
open AmbientField (Trend trend)
open ReturnCalibration (error vt)

/-!
## The route

At a nominal play we can forget almost all the packet details. We have a
linear response and receipt with spin grade. That and stationarity is
all we'll need for pricing (except a foam assay).
-/

@[expose] public section

wvariable Engine Script ReturnCalibration.Home Repinning.Base AmbientField.StageMaps

structure Route (x : FeedIn.X) (b : Tape) (T : Response) : Prop extends Film x b where
  env : x.2 = ReturnCalibration.env ReturnCalibration.Home.address.1
  stage (v f e) : ∃ F M,
    WakeConstruction.SpinGrade Dose (AmbientField.trend f).1 v e F M ∧
    T (v, f, e) = SmTime.trace F + spun x (M, (AmbientField.trend f).2)

end

/-! ## Offers from feed assays -/

section
variable [Scale] [p : Params]

variable {t : Tm} {c : ℝ} {a : Fields}

lemma narrow_cheap (h : ‖a t‖ ≤ c) (ρ) : Cheap (lookFeed (narrow a ρ) t) c := by
  have : 0 ≤ c := (norm_nonneg _).trans h
  rw [look_narrow]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (norm_zero.trans_le this)

lemma wide_clip [HarmonicTransfer.FarApart] [HarmColShift] (h : ‖a t‖ ≤ c) :
    ‖resize (a t)‖ ≤ c ∧ ‖if right ≤ t then a t else 0‖ ≤ c := by
  refine ⟨(FrameRegistration.norm_resize_apply_le _).trans h, ?_⟩
  split
  · exact h
  · exact norm_zero.trans_le ((norm_nonneg _).trans h)

lemma wide_cheap [HarmonicTransfer.FarApart] [HarmColShift] (h : ‖a t‖ ≤ c) :
    Cheap (lookFeed (wide a) t) c := by
  rw [look_wide]
  obtain ⟨hl, hr⟩ := wide_clip h
  have : 0 ≤ c := (norm_nonneg _).trans h
  refine ⟨hl, hr, ?_, ?_, ?_, ?_⟩ <;> exact norm_zero.trans_le this

lemma singular_cheap (h : ‖a t‖ ≤ c) : Cheap (lookFeed (singular a) t) c := by
  rw [look_singular]
  have : 0 ≤ c := (norm_nonneg _).trans h
  refine ⟨?_, ?_, ?_, ?_, h, ?_⟩ <;> exact norm_zero.trans_le this

lemma shadow_free : ‖(0 : 𝓡 × 𝓡)‖ ≤ shadow :=
  norm_zero.trans_le (Real.exp_pos _).le

lemma small_free : ‖(0 : FieldsAt)‖ ≤ small :=
  norm_zero.trans_le (Real.exp_pos _).le

variable [Cuts] [Weight]

public structure Mark (a : Fields) (lit : Prop) : Prop where
  prefix_fee : ∀ t < tg, G t * ‖a t‖ ≤ 1
  pin : a tg = 0
  graph : ∀ t ∈ Ioo tg ti, R13 t * ‖a t‖ ≤ 1
  light : lit → EqOn a 0 (Ioo tg ti)

structure Ticketed (f : Feed.X) (lit : Prop) (c : ℝ) : Prop where
  mark : Mark f.1.1 lit
  visc : ‖f.2.1.2‖ ≤ shadow
  rate : f.2.1.1 = 0
  tail : ∀ t ∈ late, Cheap (lookFeed f t) c

lemma mark_from_off [Cuts.OK] (h : ∀ t < ti, a t = 0) : Mark a True := by
  refine ⟨fun t ht => ?_, h _ tg_lt_ti, fun t ht => ?_, fun _ t ht => h _ ht.2⟩
  · simp [h t (ht.trans tg_lt_ti)]
  · simp [h t ht.2]

lemma pass_narrow {lit} (hm : Mark a lit) (h : ∀ t ∈ late, ‖a t‖ ≤ c) : Ticketed (narrow a) lit c :=
  ⟨hm, shadow_free, rfl, fun t ht => narrow_cheap (h t ht) 0⟩

variable [Cuts.OK]

lemma mark_zero : Mark 0 True := mark_from_off fun _ _ => MCad.zero_apply _

lemma zero_pass : Ticketed 0 True small :=
  pass_narrow mark_zero (fun _ _ => by rw [MCad.zero_apply]; exact small_free)

variable {l r : Tm} {b : Proxy}

lemma singular_pass (h : Ticket l r a b) : Ticketed (singular a) True crest :=
  ⟨mark_zero, shadow_free, rfl,
    fun _ _ => singular_cheap ((MCad.norm_apply_le _ _).trans h.norm)⟩

lemma slim_pass (hl : ti ≤ l) (h : Ticket l r a b) : Ticketed (narrow a) True crest :=
  pass_narrow (mark_from_off (fun _ ht => h.off (fun hr => ht.not_ge (hl.trans hr.1))))
    (fun _ _ => (MCad.norm_apply_le _ _).trans h.norm)

lemma wide_mark (hz : ∀ t < ti, a t = 0) : Mark (wide a).1.1 True := by
  refine mark_from_off fun t ht => ?_
  change (lookFeed (wide a) t).1.1 = 0
  rw [look_wide, hz t ht, map_zero]

variable [HarmonicTransfer.FarApart] [HarmColShift]

lemma wide_pass (hl : ti ≤ l) (h : Ticket l r a b) : Ticketed (wide a) True crest :=
  ⟨wide_mark (fun _ ht => h.off (fun hr => ht.not_ge (hl.trans hr.1))), shadow_free, rfl,
    fun _ _ => wide_cheap ((MCad.norm_apply_le _ _).trans h.norm)⟩

lemma moon_pass {ρ c m} (h : Moon a ρ c m) : Ticketed (moon a ρ c m) True small := by
  have hf := (ti_lt_tv.trans Tests.tv_fall).le
  refine ⟨wide_mark (fun _ ht => h.off (fun hr => ht.not_ge (hf.trans hr.1))),
    max_le (norm_zero.trans_le (Real.exp_pos _).le) h.visc, rfl, fun t _ => ?_⟩
  obtain ⟨hl, hr⟩ := wide_clip ((MCad.norm_apply_le _ t).trans h.norm)
  rw [look_moon]
  exact ⟨hl, hr, norm_zero.trans_le (Real.exp_pos _).le,
    (MCad.norm_apply_le _ t).trans h.center, small_free, h.len⟩

end

/-! ## Weather prices -/

section
variable [Scale] [p : Params]

omit [Scale] in
lemma small_le [HarmonicTransfer.FarApart] : small ≤ crest := by trop []

lemma gain_eq [Cuts] [Cuts.OK] [Weight] [Weight.OK] {t : Tm} (ht : t < 0.18) :
    WakeConstruction.gain t = G t := by
  unfold WakeConstruction.gain
  split
  · exact (Weight.OK.spec ‹_›).symm
  · exact (Weight.OK.ord (not_lt.mp ‹_›) (ht.trans_le Cuts.OK.g)).symm

wvariable Trend
variable {f : Feed.X} {t : Tm} {c : ℝ}

lemma sky_zero (h : f.1.1 t = 0) : SmTime.trace (trend f).1.1 t = 0 :=
  norm_le_zero_iff.mp ((Trend.sky f t).trans_eq (by rw [h, norm_zero, mul_zero]))

lemma low_zero (h : f.1.1 t = 0) : (trend f).2.1.1 t = 0 :=
  norm_le_zero_iff.mp ((Trend.low f t).trans_eq (by rw [h, norm_zero, mul_zero]))

lemma wind_zero (h : Cheap (lookFeed f t) 0) :
    (trend f).2.1.1 t = 0 ∧ (trend f).2.1.2 t = 0 :=
  ⟨low_zero (norm_le_zero_iff.mp h.narrow),
   norm_le_zero_iff.mp ((Trend.high h).trans_eq (mul_zero _))⟩

lemma rate_zero (h : f.2.1.1 = 0) : (trend f).2.2.2 = 0 :=
  MCad.ext (X := 𝓡) fun _ => by rw [Trend.rate, h, MCad.zero_apply, ite_self]

variable [Weight] {lit : Prop}

lemma Ticketed.light (h : Ticketed f lit c) (hl : lit) : Light (trend f).2.1.1 :=
  fun _ ht => by
    rw [low_zero (h.mark.light hl ht), norm_zero]
    exact (Real.exp_pos _).le

lemma Ticketed.high (h : Ticketed f lit c) (hc : 0 ≤ c) : ‖(trend f).2.1.2‖ ≤ stepFee 510 * c := by
  apply MCad.norm_le
  intro t
  by_cases ht : t ∈ late
  · exact Trend.high (h.tail t ht)
  · rw [Trend.high_off _ ht, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le hc

variable [HarmonicTransfer.FarApart]

lemma Ticketed.vis (h : Ticketed f lit c) : ‖(trend f).1.2‖ ≤ small := by
  rw [Trend.vis]
  exact h.visc.trans (by trop [])

lemma Ticketed.post (h : Ticketed f lit c) : ‖(trend f).2.2.1‖ ≤ vt (-0.0011) := by
  rw [Trend.post]
  exact (le_max_right _ _).trans (h.visc.trans (by trop []))

variable [Weight.OK]

lemma Ticketed.graph (h : Ticketed f lit c) (ht : t ∈ Ioo tg ti) :
    R13 t * ‖(trend f).2.1.1 t‖ ≤ stepFee 859 := by
  trop [Trend.low f t, h.mark.graph t ht, Weight.OK.depth_lo t]

lemma Ticketed.early (h : Ticketed f lit c) (ht : t ∈ Icc 0.18 tg) :
    ‖(trend f).2.1.1 t‖ ≤ earlyLimit := by
  rcases ht.2.eq_or_lt with rfl | hu
  · rw [low_zero h.mark.pin, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  · have b := h.mark.prefix_fee _ hu
    rw [Weight.OK.ord ((show _ ≤ (0.18 : Tm) from by norm_num).trans ht.1) hu] at b
    trop [Trend.low f t, b]

variable [Cuts.OK]

lemma Ticketed.sky (h : Ticketed f lit c) (ht : t ∈ WakeConstruction.window) :
    WakeConstruction.gain t * ‖SmTime.trace (trend f).1.1 t‖ ≤ WakeConstruction.allowance := by
  rw [gain_eq ht.2]
  trop [Trend.sky f t, h.mark.prefix_fee _ (ht.2.trans_le Cuts.OK.g), Weight.OK.lo t]

end

section
variable [Scale] [p : Params]

wvariable Pace
variable {x : FeedIn.X}

omit [Pace] in
lemma run_at (hx : Engine.run.Ok x) (d : FeedIn.X) :
    Engine.run.At (x, d) (Engine.run.run (x, d)) :=
  ⟨hx, rfl⟩

lemma spun_early (hx : Engine.run.Ok x) (d) {t : Tm} (ht : t < 0.18) : spun x d t = 0 :=
  (Pace.timed (run_at hx d)).vel (fun h => ht.not_ge h.1)

lemma spun_through (hx : Engine.run.Ok x) {w s} (hw : AmbientField.Through s w 0) :
    EqOn (spun x (0, w)) 0 (Ico 0 s) := by
  apply EqOn.trans (Pace.causal_vel (run_at hx (0, w)) (Pace.reg.at_rest hx)
    rfl ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩ hw)
  change EqOn (SmTime.trace 0) _ _
  rw [map_zero]
  exact fun _ _ => MCad.zero_apply _

wvariable Trend Script
variable {b : Tape} {T : Response} {f : Feed.X}

/-! ### Quiet -/

public lemma Route.quiet (h : Route x b T) (hf : Quiet f) (e) (t) (ht : t ∈ Ico 0 left) :
    T (0, f, e) t = 0 := by
  obtain ⟨_, _, hg, he⟩ := h.stage 0 f e
  rw [he, MCad.add_apply, spun_early h.ok _ (ht.2.trans left_lt), add_zero]
  refine hg.quiet rfl (fun _ ht => sky_zero (hf.1 _ ht.2)) ?_ t ht.2
  rw [Trend.vis, hf.2]

/-! ### Bright deals -/

variable [HarmonicTransfer.FarApart] [Weight] [Weight.OK] [Cuts.OK] {c : ℝ} {lit : Prop}

variable [Main.Downbeat]

lemma Route.deal (h : Route x b T) (hf : Ticketed f lit c) (hc : c ≤ crest) (hc0 : 0 ≤ c)
    {v e : Cue} (hv : ‖v‖ ≤ 1) (he : ‖e - v‖ ≤ Real.exp (-Expo.memOrd))
    {w} (visit : ∃ g, AmbientField.Visit (trend f).2.1.2 w g) :
    Deal (T (0, f, e)) v lit w := by
  have req : ‖e‖ ≤ WakeConstruction.request :=
    um_pass (he.trans (by trop [])) (hv.trans (by trop []))
  obtain ⟨F, M, hg, E⟩ := h.stage 0 f e
  obtain ⟨price, dose⟩ := hg.bright rfl (fun _ => hf.sky) hf.vis req
  rw [norm_sub_rev] at he
  refine ⟨⟨x, (M, _), h.ok, ⟨hv, dose v he, fun _ => hf.early, fun _ => hf.graph,
    (hf.high hc0).trans (by trop [hc, hc0]), hf.post, ?_⟩, hf.light, visit, ?_⟩, fun t ht => ?_⟩
  · rw [rate_zero hf.rate, norm_zero]
    exact (Real.exp_pos _).le
  · intro t ht
    rw [E, MCad.add_apply, hg.emits _ (fun h => h.2.not_ge ht.1), zero_add]
  · rw [E, MCad.add_apply, spun_early h.ok _ ht.2, add_zero, ← gain_eq ht.2]
    exact (price t).trans_eq (Real.exp_neg _)

lemma Route.ticket (h : Route x b T) (hf : Ticketed f lit crest)
    {w} (hw : ∃ g, AmbientField.Visit (trend f).2.1.2 w g) : Deal (drift T f) 0 lit w :=
  h.deal hf le_rfl (Real.exp_pos _).le
    (norm_zero.trans_le zero_le_one)
    (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) hw

variable {a : Fields}

section
variable [AmbientField.Visits] {b₀ : Proxy} {l r : Tm}

public lemma Route.slim (h : Route x b T) (hl : ti ≤ l) (hlr : l ≤ r) (hr : r ≤ right)
    (ht : Ticket l r a b₀) : Deal (drift T (narrow a)) 0 True (PressureCalendar.slimWind b₀) :=
  h.ticket (slim_pass hl ht) (AmbientField.Visits.slim hl hlr hr ht)

public lemma Route.wider [HarmColShift] (h : Route x b T) (hl : ti ≤ l) (hlr : l ≤ r)
    (hr : r ≤ Age.last) (ht : Ticket l r a b₀) :
    Deal (drift T (wide a)) 0 True (PressureCalendar.wideWind b₀) :=
  h.ticket (wide_pass hl ht) (AmbientField.Visits.wide hl hlr hr ht)

public lemma Route.sing (h : Route x b T) (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ Age.last)
    (ht : Ticket l r a b₀) : Deal (drift T (singular a)) 0 True (PressureCalendar.singWind b₀) :=
  h.ticket (singular_pass ht) (AmbientField.Visits.sing hl hlr hr ht)

end

wvariable Timed

lemma Route.small_deal (h : Route x b T) (hf : Ticketed f lit small)
    {v e : Cue} (hv : ‖v‖ ≤ 1) (he : ‖e - v‖ ≤ Real.exp (-Expo.memOrd)) :
    Deal (T (0, f, e)) v lit 0 := by
  have h0 : 0 ≤ small := (Real.exp_pos _).le
  refine h.deal hf small_le h0 hv he
    (AmbientField.visit_of_model Timed.entrance 0 (norm_zero.trans_le (Real.exp_pos _).le) ?_ ?_)
  · rw [sub_zero]
    refine MCad.IILe.of_slow (Age.slow_last.of_le ti_pos.le ti_last.le) Age.slow_last
      ((hf.high h0).trans ?_)
    trop []
  · intro t _ y _ _
    rw [MCad.zero_apply, AmbientField.Basin.hear_zero]
    rfl

lemma Route.small (h : Route x b T) (hf : Ticketed f lit small) : Deal (drift T f) 0 lit 0 :=
  h.small_deal hf (norm_zero.trans_le zero_le_one)
    (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le)

public lemma Route.marked (h : Route x b T) (hm : Mark a lit)
    (ha : EqOn a 0 late) : Deal (drift T (narrow a)) 0 lit 0 :=
  h.small (pass_narrow hm fun _ ht => by rw [ha ht]; exact small_free)

public lemma Route.mild [HarmColShift] (h : Route x b T) {ρ c m} (hm : Moon a ρ c m) :
    Deal (drift T (moon a ρ c m)) 0 True 0 :=
  h.small (moon_pass hm)

public lemma Route.cue (h : Route x b T) {v e} (hv : ‖v‖ ≤ 1)
    (he : ‖e - v‖ ≤ Real.exp (-Expo.memOrd)) :
    Deal (T (0, 0, e)) v True 0 :=
  h.small_deal zero_pass hv he

end

/-! ## Retiring the post-weather -/

section
variable [Scale] [p : Params]
wvariable Trend
variable {f : Feed.X} {t : Tm}

lemma blank_through [Cuts.OK] {s}
    (hi : ∀ t ∈ Ico 0 s, 0.18 ≤ t → Cheap (lookFeed f t) 0)
    (hv : f.2.1.2.2 = 0) (hr : f.2.1.1 = 0) :
    AmbientField.Through s (trend f).2 0 := by
  have both (t) (ht : t ∈ Ico 0 s) : (trend f).2.1.1 t = 0 ∧ (trend f).2.1.2 t = 0 :=
    (lt_or_ge t 0.18).elim
      (fun he => ⟨Trend.low_off _ (fun h => he.not_ge h.1),
        Trend.high_off _ (fun h => (he.trans ti_lower).not_ge h.1)⟩)
      (fun he => wind_zero (hi t ht he))
  refine ⟨fun t ht => (both t ht).1.trans (MCad.zero_apply _).symm,
    fun t ht => (both t ht).2.trans (MCad.zero_apply _).symm,
    (Trend.post _).trans hv, ?_⟩
  rw [rate_zero hr]
  exact fun _ _ => rfl

wvariable Script Pace HarmonicTransfer.FarApart Cuts.OK
variable {x : FeedIn.X} {b : Tape} {T : Response} {a : Fields}

public lemma Route.dry [HarmColShift] (h : Route x b T) (ha : EqOn a 0 (Ico 0 right)) :
    EqOn (drift T (wide a)) 0 (Ico 0 right) := by
  have free : ∀ t ∈ Ico 0 right, Cheap (lookFeed (wide a) t) 0 :=
    fun t ht => wide_cheap (by rw [show a t = 0 from ha ht, norm_zero])
  have sub : WakeConstruction.window ⊆ Ico 0 right :=
    Ico_subset_Ico (by norm_num) (ti_lower.trans ti_right).le
  obtain ⟨F, M, hg, e⟩ := h.stage 0 (wide a) 0
  obtain ⟨rfl, rfl⟩ := hg.blank rfl rfl
    (fun _ ht => sky_zero (norm_le_zero_iff.mp (free _ (sub ht)).narrow)) (Trend.vis _)
  rw [drift, e, map_zero, zero_add]
  exact spun_through h.ok (blank_through (fun _ ht _ => free _ ht) rfl rfl)

public lemma Route.ash (h : Route x b T) {v ρ}
    (hv : ‖v‖ ≤ cargo 5.3) (ha : Ash a ρ) (t) (ht : t ∈ Age.life) :
    ‖T (v, narrow a ρ, 0) t‖ ≤ WakeConstruction.tiny := by
  let f := narrow a ρ
  have gone (s) (hs : 0.147 ≤ s) : a s = 0 :=
    ha.off (fun h => h.2.not_ge (le_trans (by norm_num) hs))
  obtain ⟨_, _, hg, e⟩ := h.stage v f 0
  have vis : (trend f).1.2 = (ρ, 0) := Trend.vis _
  obtain ⟨bound, rfl⟩ := hg.ash rfl (hv.trans (by trop [])) (by
      intro s _
      have bs : ‖f.1.1 s‖ ≤ stepFee 693 := (MCad.norm_apply_le _ _).trans ha.norm
      exact (Trend.sky f s).trans (by trop [bs]))
    (by
      rw [vis]
      exact max_le (ha.visc.trans (by trop [])) (norm_zero.trans_le (Real.exp_pos _).le))
    (fun _ hs => sky_zero (gone _ hs.1))
    (by rw [vis])
  change ‖T (v, f, 0) t‖ ≤ _
  have extinct : spun x (0, (trend f).2) t = 0 :=
    spun_through h.ok (blank_through (fun _ _ hs =>
      narrow_cheap (by rw [gone _ (le_trans (by norm_num) hs), norm_zero]) ρ) rfl rfl) ht
  rw [e, MCad.add_apply, extinct, add_zero]
  exact bound t

end

end StableCascade.ProbeEstimates

end

end OAI.MathematicalPhysics.NavierStokes
