module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Stamp.Timing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
public import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference

/-!
# Calendars for real stamps

Uniform consequences of the desk and dial timing; match each
pair of screens to its depth profile and wide temporal widths.
On T₂ the uses of monotonicity need care: we are pricing the side
which *dips*.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame.Stamp

open Analysis.AsymptoticField MovingDomain ApertureScript Orr StressInverse Cadence PortEnvironment
open ClockAgreement Set
open BufferedCylinder (Day Hall Dates PaidOK)
open Material (Farm)
open HarmonicTransfer (FarApart)
open scoped FastCol

open PortEnvironment.Watch (scan_region scan_ord scan_near scan_slot scan_exposed)

namespace Almanac
open Ports Slot

variable [Scale] [p : Params] [FarApart]
variable {t w : 𝓡}

/-! ### Runway and days -/

variable {d : ProbeBudget}

lemma exposed_days (h : d.Timing) : exposure ⊆ d.days := by
  intro t ht
  have after : d.act ≤ t :=
    h.endAct.trans (le_trans (by norm_num) (ExposureLaw.later ht).le)
  exact ⟨h.final _ h.act_days.1 _ ht.1 after, ProbeBudget.active_upper after h.act_days.2⟩

omit [FarApart] in
lemma days_open (h : d.clock.OK) : OpenRep d.days :=
  h.openRep.inter (openRep_after _)

omit [FarApart] in
lemma last_exposed : last ∈ exposure :=
  ⟨last_mem_hours, Or.inl one_lt_last.le⟩

lemma pad_bound (d : ProbeBudget) : (rateH d)⁻¹ < Watch.margin := by
  unfold rateH
  cases d.tier <;> tfast

lemma scan_gap (d : ProbeBudget) : (rateH d)⁻¹ ≤ Watch.gap :=
  (pad_bound d).le.trans (by tfast)

lemma make_runway (h : d.Timing) : Runway d := by
  obtain ⟨lo, mid, hi, l, r⟩ := Watch.signal_gaps h.dial
  refine ⟨scan_exposed.trans (exposed_days h), ?_,
    ⟨lo, mid, hi⟩, (scan_gap d).trans l, (scan_gap d).trans r⟩
  intro t ht w hw x hx
  exact (h.dial.slim (scan_exposed ht).1 (scan_slot ht).1.le hw).trans_lt (lt_mul_of_one_lt_left
    (inv_pos.mpr h.dial.pos) (by rwa [← fixed_one, fixed_lt]))

omit p [FarApart] in
lemma slit_add {z : 𝓡} (hz : z ∈ MovingDomain.slit) : ‖t + z * w - t‖ ≤ ‖w‖ := by
  rw [add_sub_cancel_left, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (MovingDomain.norm_le_of_slit hz)

omit [FarApart] in
lemma rateH_pos (d : ProbeBudget) : 0 < rateH d := Real.exp_pos _

/-- The fast run uses a uniform width on scan, covered by its
buffer; the slow run below takes the full desk day widths. -/
lemma run_fast (d : ProbeBudget) (land) (hland : (lot d land).OK) :
    (fastRun d land).Good where
  time := by
    refine MovingDomain.plate_ok (S := scan) (P := {v | ‖v‖ ≤ (rateH d)⁻¹}) ?_ ?_
    · simpa [Metric.closedBall] using
        (Metric.closedBall_mem_nhds (0 : 𝓡) (inv_pos.mpr (rateH_pos d)))
    · intro t ht v hv z hz
      exact scan_near ht
        ((slit_add hz).trans_lt (lt_of_le_of_lt hv (pad_bound d)))
  land := hland
  ord := scan_ord
  diameter _ ht _ hu := um_sub (norm_hours (scan_exposed hu).1) (norm_hours (scan_exposed ht).1)
  widths _ _ _ hv := le_trans hv ((pad_bound d).le.trans (by tfast))

lemma run_slow (h : d.Timing) (c : d.clock.OK) (land) (hland : (lot d land).OK) :
    (slowRun d land).Good where
  time := by
    refine (c.restrict (days_open c) inter_subset_left ?_).sheet
    intro t s ht hs
    exact ⟨c.mem ht.1 hs, (h.same_active ht.1 hs).mpr ht.2⟩
  land := hland
  ord := h.days_ord
  diameter _ ht _ hu := h.norm_sub hu.1 ht.1
  widths _ ht _ hv :=
    (c.norm_le ht.1 hv).trans (c.span_le_of_diam ht.1 fun _ hu => h.norm_sub hu ht.1)

/-! ### Binding the two paths to the almanac -/

variable {a : Almanac}

lemma active_days (h : a.d.Timing) (c : a.d.clock.OK) :
    IsOpen a.active ∧ scan ⊆ a.active ∧ a.active ⊆ a.d.days := by
  have u := (make_runway h).days
  unfold active
  cases a.tier
  · exact ⟨scan_region.isOpen, Subset.rfl, u⟩
  all_goals exact ⟨(days_open c).isOpen, u, Subset.rfl⟩

omit [FarApart] in
lemma slow_a (a : Almanac) : a.slow.a = a.d.act := by
  unfold slow
  cases a.tier <;> rfl

omit [FarApart] in
lemma slow_b (a : Almanac) : a.slow.b = last := by
  unfold slow
  cases a.tier <;> rfl

abbrev deskChoice (st : Tier) := st.which Launch.Duo Launch.Strip Launch.K
abbrev wideChoice (st : Tier) := st.which Launch.Proto Launch.Strip Launch.Strip

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

abbrev wider (a : Almanac) := (wideChoice a.tier).dial

/-- The depth and timing data about each path pair to be checked for
each launch separately. All clock widths and intra-day invariances
then follow uniformly. -/
structure Forecast (a : Almanac) (R : ℕ → ℝ) (g : ℕ → 𝓡 → ℝ) : Prop where
  timing : a.d.Timing
  dial : a.d.dial = (deskChoice a.tier).dial
  wide : a.wide = a.wider.width
  same : a.d.U = a.c.U
  launch : a.d.launch = a.c.a
  era : a.c.OK
  deep : a.deep = g a.pair.deep
  shallow : a.shallow = g a.pair.shallow
  line : GaugeLine a.pair.track R g
  cmp : a.pair.deep ≤ a.pair.shallow
  valid : a.pair.shallow ≤ a.pair.track.m
  down (i) : i ≤ a.pair.track.m → a.Down (g i) (a.pair.track.start i)
  ceiling : R a.pair.deep ≤ a.top
  ceiling' : R a.pair.shallow ≤ a.short
  band : a.active ⊆ (LaunchDepth.Track.suffixBand a.pair.track) a.pair.shallow
  late {t : 𝓡} : t ∈ a.active → a.deep t ≤ a.late
  exposed {t : 𝓡} : t ∈ exposure → a.deep t = 1
  window {t : 𝓡} : t ∈ a.d.dial.window → a.tier.fee 303 336 400 ≤ a.deep t

namespace Forecast

variable {R : ℕ → ℝ} {g : ℕ → 𝓡 → ℝ} (h : a.Forecast R g)

include h

lemma clock : a.d.clock.OK := by
  rw [ProbeBudget.clock, h.same]
  exact h.timing.dial.screen ..

lemma slow : a.Slow := by
  have rn := (rateH_pos a.d).le
  refine ⟨run_slow h.timing h.clock, a.slow_a.symm ▸ h.timing.act_days,
    fun t ht he => ⟨ht, ProbeBudget.active_upper (a.slow_a.symm.trans_le he) h.timing.act_days.2⟩,
    ?_, ?_⟩
  · intro t ht w hw
    have b := h.timing.dial.width_bound (h.timing.hours ht.1) hw
    refine (mul_le_mul_of_nonneg_right b rn).trans_lt ?_
    rw [h.dial]
    unfold Almanac.slow Almanac.tier rateH
    cases a.d.tier <;> tfast
  · rw [a.slow_b]
    intro t ht he
    refine (mul_le_mul_of_nonneg_right (hours_right (h.timing.hours ht) he) rn).trans_lt ?_
    unfold horizon Almanac.slow Almanac.tier rateH
    rw [norm_beat]
    cases a.d.tier <;> tfast

omit h

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [FarApart] in
lemma span (line : GaugeLine a.pair.track R g) {i} (v : i ≤ a.pair.track.m)
    {z} (b : R i ≤ z) :
    Span (g i) (LaunchDepth.Track.screen a.pair.track i) z where
  op := (LaunchDepth.Track.open_screen a.pair.track _).isOpen
  ord := LaunchDepth.Track.ord_screen a.pair.track _
  hours := inter_subset_left
  range _ := ⟨line.one_le v _, (line.ceiling v _).trans b⟩

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] in
lemma scan_reach (ht : t ∈ scan) : a.scanRad ≤ reach t / a.tag := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (scan_slot ht).2.2 (by exact (Real.exp_pos _).le))
  unfold scanRad rateH tag tier
  cases a.d.tier <;> tfast

variable [Encore] [Act] [GridOK] [BufferedCylinder.Dates] [Calendar]

lemma ok : a.wider.OK :=
  (wideChoice a.tier).dial_ok

include h

lemma wide_bound (ht : t ∈ a.d.U) (hw : w ∈ a.wide t) :
    ‖w‖ ≤ a.ink ∧ ‖w‖ ≤ reach t / a.tag := by
  rw [h.wide] at hw
  have D := ok (a := a)
  constructor
  · refine (D.width_bound (h.timing.hours ht) hw).trans ?_
    unfold ink wider
    cases a.tier <;> tfast
  · refine ((D.norm_le hw).trans (D.span_le _)).trans ?_
    rw [mul_div_assoc, div_eq_mul_inv (reach t)]
    apply mul_le_mul_of_nonneg_left _ (reach_pos _).le
    unfold tag wider
    cases a.tier <;> tfast

lemma day (ht : t ∈ a.d.U) (hw : w ∈ a.wide t) {z : 𝓡} (hz : z ∈ MovingDomain.slit) :
    t + z * w ∈ a.d.U ∧ a.deep (t + z * w) = a.deep t := by
  rw [h.wide] at hw
  have W := ok (a := a)
  have s := h.same.subset ht
  have ts := W.clock.same_slit s.1 hw hz
  rw [h.deep, h.same]
  exact ⟨(W.screen ..).mem s ts, h.line.nearby (h.cmp.trans h.valid) (W.same_collar s.1 ts)⟩

lemma width_sub (t) : a.d.clock.width t ⊆ a.wide t := by
  rw [h.wide]
  apply Dial.Sub.width _ ok
  rw [h.dial]
  unfold wider
  cases a.tier
  · exact Launch.step₂
  · exact Dial.Sub.refl _
  · exact Launch.stepK

lemma covers_scan (k : a.tier = .K) (ht : t ∈ scan) (hw : ‖w‖ ≤ a.scanRad) :
    w ∈ a.wide t := by
  rw [h.wide]
  left
  apply hw.trans_lt
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right (scan_slot ht).2.2 ok.load_pos.le)
  unfold scanRad rateH wider tier
  rw [show a.d.tier = .K from k]
  tfast

lemma stamps : a.Timed := by
  have v := h.cmp.trans h.valid
  obtain ⟨op, ss, sa⟩ := active_days (a := a) h.timing h.clock
  have incl := sa.trans inter_subset_left
  have hrs := incl.trans h.timing.hours
  exact {
    deep := by rw [h.deep, h.launch]; exact h.down _ v
    deepShort := by rw [h.shallow]; exact h.down _ h.valid
    window := h.window
    exposed := exposed_days h.timing
    same := h.same
    launch := h.launch
    era := h.era
    span := by rw [h.same, h.deep]; exact span h.line v h.ceiling
    part := by rw [h.shallow]; exact span h.line h.valid h.ceiling'
    runway := make_runway h.timing
    slow := fun _ => h.slow
    fast_ok := run_fast _
    opened := op
    scan_active := ss
    suffix := fun _ ht => ⟨hrs ht, h.band ht⟩
    in_long := incl
    late := h.late
    scan_depth := fun ht => h.exposed (scan_exposed ht)
    same_price := by
      rw [h.deep, h.shallow]
      exact fun _ ht => h.line.same h.cmp h.valid (h.band ht)
    wide_zero := fun ht => h.width_sub _ (h.clock.zero ht)
    has_width := fun _ => h.width_sub _
    day := fun _ ht _ hw _ => h.day ht hw
    ink := fun _ ht _ hw => (h.wide_bound ht hw).1
    reach := fun _ ht _ hw => (h.wide_bound ht hw).2
    for_scan := fun _ => scan_reach
    for_scan_K := fun k _ ht _ => h.covers_scan k ht
  }

end Forecast

/-! ### Extra geometry for shape estimates -/

/-- Ordinary planner's reach; depth separation threshold. -/
abbrev sep (a : Almanac) := a.tier.fee 339 339 513.5

structure Current (a : Almanac) : Prop where
  timed : a.Timed
  timing : a.d.Timing
  visits : DepthVisits a.deep
  /-- Depth is monotone once it is small enough. -/
  anti {x y} : x ≤ y → a.deep x ≤ a.sep → a.deep y ≤ a.deep x
  /-- Else we may have to cross the dip on our way to analysis time y. -/
  turn {x y} : x ≤ y → a.deep y ≤ a.sep →
    (∀ t ∈ Icc x y, a.deep t ≤ a.deep x) ∨
    (∃ t ∈ Icc x y, a.b ≤ a.deep t)

end Almanac

/-! ### Matching the calendars -/

namespace Almanac
variable [Scale] [p : Params]

open Ports WindingPlacement

-- Geometry hypotheses in one block (individual lemmas can use fewer).

wvariable FarApart GridOK BufferedCylinder.Dates Calendar Routes
  BufferedCylinder.PaidOK ShortGates Depth₁ Depth₂ Atlas.DipOrder
  LaunchLabels.Address Material.Farm

variable {i : ℕ} {t : 𝓡}

omit [Encore] [Act] [GridOK] [Calendar] [Routes] [BufferedCylinder.Appointment]
  [BufferedCylinder.Signal] [PaidOK] [ShortGates] [Depth₁] [Interlude]
  [Depth₂] [Atlas.DipOrder] [LaunchLabels.Address] [Farm] in
lemma exposed_tail (ht : t ∈ exposure) : t ∈ (LaunchDepth.Track.suffixBand t1) t1.m :=
  (ReferenceMotion.exposure_subset_common le_rfl ht).2

omit [Encore] [Act] [GridOK] [Calendar] [Routes] [BufferedCylinder.Appointment]
  [BufferedCylinder.Signal] [PaidOK] [ShortGates] [Interlude]
  [Depth₂] [Atlas.DipOrder] [LaunchLabels.Address] [Farm] in
lemma exposed_depth (v : i ≤ t1.m) (ht : t ∈ exposure) : d₁ i t = 1 :=
  ReferenceMotion.shallow v (exposed_tail ht)

omit [Encore] [Act] [GridOK] [Dates] [Calendar] [Routes] [BufferedCylinder.Appointment]
  [BufferedCylinder.Signal] [PaidOK] [ShortGates] [Depth₁] [Interlude]
  [Depth₂] [Atlas.DipOrder] [LaunchLabels.Address] [Farm] in
/-- The window only overruns the nominal gate within the depth collar. -/
lemma window_gate (L : Launch) (ht : t ∈ L.dial.window) :
    t ∈ (LaunchDepth.Track.toGate t1) L.pinGate := by
  apply toGate.mpr
  apply Fringe.trans ((Dial.mem_sharpRight.mp ht.2).weaken (by tfast))
  apply Fringe.ball
  change ‖_ + 2 * spacer - _‖ < _
  rw [add_sub_cancel_left, norm_mul]
  norm_num
  tfast

omit [FarApart] [Dates] [Calendar] [Routes] [BufferedCylinder.Appointment] [BufferedCylinder.Signal]
  [PaidOK] [ShortGates] [Interlude] [Depth₂] [Atlas.DipOrder] [LaunchLabels.Address] [Farm] in
lemma down_first {a : Almanac} (v : i ≤ t1.m) :
    a.Down (d₁ i) (t1.start i) := by
  intro x _ y hy
  rcases mem_uIcc.mp hy with h | h
  · exact Depth₁.anti i h.2
  · exact (Depth₁.line.ceiling v _).trans
      (Depth₁.line.toGate le_rfl v
        (toGate.mpr (.le (h.2.trans (GridOK.timed₁.laws.start_lt v).le))))

variable (c : Cargo)

/-! ### Duo and Strip -/

omit [Interlude] [Depth₂] [Atlas.DipOrder] in
lemma duo_forecast : (bookE c).Forecast R₁ d₁ where
  timing := Launch.Duo.timing c
  dial := rfl
  wide := rfl
  same := rfl
  launch := rfl
  era := layoutE.ok
  deep := rfl
  shallow := rfl
  line := Depth₁.line
  cmp := ShortGates.n_e.le
  valid := ShortGates.nearE.lt.le
  down _ v := down_first v
  ceiling := GridOK.n.hi.trans (by change _ ≤ price 420.1; tfast)
  ceiling' := ShortGates.nearE.hi.trans (by tfast)
  band := fun _ ht => Routes.routes₁.suffix_anti ShortGates.nearE.lt.le le_rfl
    (exposed_tail (scan_exposed ht))
  late ht := (exposed_depth GridOK.n.lt.le (scan_exposed ht)).trans_le
    (by change _ ≤ price 300; tfast)
  exposed ht := exposed_depth GridOK.n.lt.le ht
  window ht := by
    have nij := (Launch.n_to_p.trans Launch.p_to_e).le
    exact le_trans (by change price 303 ≤ _; tfast)
      (GridOK.e.lo.trans (Depth₁.line.toGate nij GridOK.e.lt.le (window_gate .Duo ht)))

omit [GridOK] [Dates] [Calendar] [Routes] [PaidOK] [ShortGates]
  [Depth₁] [Interlude] [Depth₂] [Atlas.DipOrder] in
lemma strip_band (ht : t ∈ (bookP c).active) : t ∈ (LaunchDepth.Track.suffixBand t1) activateP :=
  suffixBand.mpr (PortEnvironment.snow_after ht.2)

omit [Interlude] [Depth₂] [Atlas.DipOrder] in
lemma strip_forecast : (bookP c).Forecast R₁ d₁ where
  timing := Launch.Strip.timing c
  dial := rfl
  wide := rfl
  same := rfl
  launch := rfl
  era := layoutP.ok
  deep := rfl
  shallow := rfl
  line := Depth₁.line
  cmp := ShortGates.star_p.le
  valid := ShortGates.nearP.lt.le
  down _ v := down_first v
  ceiling := GridOK.star.hi.trans (by change _ ≤ price 450.1; tfast)
  ceiling' := ShortGates.nearP.hi.trans (by tfast)
  band := fun _ ht => Routes.routes₁.suffix_anti
    (ShortGates.p_n.trans (Launch.n_to_p.trans GridOK.p_act)).le
    GridOK.actP.lt.le (strip_band c ht)
  late ht := (Depth₁.line.suffixBand GridOK.star.lt.le GridOK.actP.lt.le (strip_band c ht)).trans
    (GridOK.actP.hi.trans (by change _ ≤ price 335.2; tfast))
  exposed ht := exposed_depth GridOK.star.lt.le ht
  window ht := le_trans (by change price 336 ≤ _; tfast) <|
    GridOK.nodeP_near.lo.trans (Depth₁.line.toGate Launch.star_to_p.le
      GridOK.nodeP_near.lt.le (window_gate .Strip ht))

omit [Routes] [BufferedCylinder.Appointment] [BufferedCylinder.Signal]
  [PaidOK] [ShortGates] [Atlas.DipOrder] [LaunchLabels.Address] [Farm] in
lemma Forecast.first {a : Almanac} (h : a.Forecast R₁ d₁)
    (eq : a.pair.track = t1) : a.Current where
  timed := h.stamps
  timing := h.timing
  visits := by
    rw [h.deep]
    exact Depth₂.visits₁ (eq ▸ h.cmp.trans h.valid)
  anti hxy _ := by rw [h.deep]; exact Depth₁.anti _ hxy
  turn _ _ := Or.inl (fun _ ht => by rw [h.deep]; exact Depth₁.anti _ ht.1)

omit [Atlas.DipOrder] in
lemma duo_current : (bookE c).Current := (duo_forecast c).first rfl

omit [Atlas.DipOrder] in
lemma strip_current : (bookP c).Current := (strip_forecast c).first rfl

/-! ### K launch: after the dip -/

omit [Dates] [Calendar] [Routes] [PaidOK] [ShortGates] [Depth₁] in
lemma deep_k (v : i ≤ t2.m) : (bookK c).Down (d₂ false i) (t2.start i) := by
  intro x high y hy
  apply Atlas.dipped_before v _ hy
  by_contra! low
  have d := Atlas.one_dipped v x
  have e : (splitDepth ^ 4) ≤ (bookK c).b ^ 5 := by tfast
  exact high.not_ge ((pow_le_pow_left₀ (zero_le_one.trans d) low _).trans e)

omit [GridOK] [Dates] [Calendar] [Routes] [BufferedCylinder.Appointment]
  [BufferedCylinder.Signal] [PaidOK] [ShortGates] [Depth₁] [LaunchLabels.Address] [Farm] in
lemma phase (v : i ≤ t2.m) (h : d₂ false i t ≤ price 513.5) : dipEnd < t :=
  lt_of_not_ge fun he =>
    (show price 513.5 < dipDepth by tfast).not_ge ((Atlas.dip_floor v he).trans h)

omit [FarApart] [GridOK] [Dates] [Calendar] [Routes]
  [BufferedCylinder.Appointment] [BufferedCylinder.Signal] [PaidOK]
  [ShortGates] [Depth₁] [Atlas.DipOrder] [LaunchLabels.Address] [Farm] in
lemma final_segment {x y : 𝓡} (hxy : x ≤ y) (hx : dipEnd ≤ x) :
    d₂ false i y ≤ d₂ false i x :=
  Depth₂.tail i hx (hx.trans hxy) hxy

omit [Dates] [Calendar] [Routes] [BufferedCylinder.Appointment] [BufferedCylinder.Signal]
  [PaidOK] [ShortGates] [Depth₁] [LaunchLabels.Address] [Farm] in
/-- Through depth `price 519`, it doesn't matter whether we use
the dipped or monotone profile to lower bound the depth. -/
lemma floor_of_base {r} (cap : r ≤ price 519)
    (base : r ≤ Atlas.depth nodeV t) :
    r ≤ d₂ false nodeV t := by
  rcases Atlas.dock Atlas.nodeV_le t with e | e
  · exact base.trans_eq e.symm
  · exact cap.trans ((show price 519 ≤ dipDepth by tfast).trans e.2)

omit [BufferedCylinder.Appointment] [BufferedCylinder.Signal]
  [PaidOK] [ShortGates] [LaunchLabels.Address] [Farm] in
lemma at_rise (h : t ≤ Era.rise) : price 519 ≤ d₂ false nodeV t :=
  floor_of_base le_rfl (le_trans (by tfast) (Atlas.rise_depth Atlas.nodeV_le h))

omit [Dates] [BufferedCylinder.Appointment] [BufferedCylinder.Signal]
  [PaidOK] [ShortGates] [LaunchLabels.Address] [Farm] in
lemma window_depth (ht : t ∈ Launch.K.dial.window) :
    price 400 ≤ d₂ false nodeV t := by
  refine floor_of_base (by tfast)
    ((le_trans (by tfast) GridOK.q.lo).trans ((Atlas.depth_gate Atlas.nodeV_le
      GridOK.q.lt.le).symm.trans_le ?_))
  rcases toGate.mp (window_gate .K ht) with before | near
  · exact Depth₂.anti _ before
  · exact ((Depth₂.line true).nearby Atlas.nodeV_le near).symm.le

omit [Dates] [Calendar] [Routes] [PaidOK] [ShortGates] [Depth₁] [Depth₂] [Atlas.DipOrder] in
lemma k_band (ht : t ∈ (bookK c).active) :
    t ∈ Atlas.J ∧ t ∈ (LaunchDepth.Track.suffixBand t1) activateQ := by
  have suf : t ∈ (LaunchDepth.Track.suffixBand t1) activateQ :=
    suffixBand.mpr (PortEnvironment.snow_after ht.2)
  exact ⟨Atlas.tail_J GridOK.actQ.lt.le ht.1.1 suf, suf⟩

omit [ShortGates] in
lemma k_forecast : (bookK c).Forecast R₂ (d₂ false) where
  timing := Launch.K.timing c
  dial := rfl
  wide := rfl
  same := rfl
  launch := rfl
  era := layoutK.ok
  deep := rfl
  shallow := rfl
  line := Depth₂.line false
  cmp := Atlas.nodeV_le
  valid := le_rfl
  down _ := deep_k c
  ceiling := GridOK.v.hi.trans (by change _ ≤ price 811.1; tfast)
  ceiling' := Depth₂.endR.trans_le (by tfast)
  band := fun _ ht => Atlas.neck_J (k_band c ht).1
  late ht := (Depth₂.late false Atlas.nodeV_le (k_band c ht).1.2).trans_le
    ((Atlas.tail_depth GridOK.actQ.lt.le (k_band c ht).2).trans
      (GridOK.actQ.hi.trans (by change _ ≤ price 510.2; tfast)))
  exposed {t} ht :=
    have j : t ∈ Atlas.J := Atlas.tail_J le_rfl ht.1 (exposed_tail ht)
    (Depth₂.late false Atlas.nodeV_le j.2).trans (exposed_depth (Nat.zero_le _) ht)
  window ht := window_depth ht

omit [ShortGates] in
lemma k_current : (bookK c).Current where
  timing := (k_forecast c).timing
  timed := (k_forecast c).stamps
  visits := Depth₂.visits₂ false Atlas.nodeV_le
  anti hxy hx := final_segment hxy (phase Atlas.nodeV_le hx).le
  turn {x y} _ hy := by
    rcases le_total dipEnd x with cut | cut
    · exact Or.inl (fun _ ht => final_segment ht.1 cut)
    · exact Or.inr ⟨dipEnd, ⟨cut, (phase Atlas.nodeV_le hy).le⟩,
        le_trans (by tfast) (Atlas.dip_split Atlas.nodeV_le).symm.le⟩

end Almanac
end PressureFeedback.LeadingFrame.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
