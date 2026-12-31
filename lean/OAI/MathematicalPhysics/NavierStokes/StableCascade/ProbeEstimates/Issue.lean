module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Billing
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Invoice
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ActivationMemory.Scoreboard
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Results
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Assay
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Once
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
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

/-! ## Exposures -/

section
wvariable Engine Script AmbientField.Clockwise

/-- When the atmosphere leaves no writing sky, there is no writing
contribution or initial velocity at activation. -/
private lemma clearSky {x b T} (h : Route x b T) {f d} (hd : Clock f d) :
    drift T f = spun x (0, (AmbientField.trend f).2) := by
  obtain ⟨F, M, grade, eq⟩ := h.stage 0 f 0
  obtain ⟨_, _, test⟩ := AmbientField.Clockwise.test
  rw [test.sky hd] at grade
  have van t : SmTime.trace (0 : CapsuleExposure.Sky.X).1 t = 0 := by
    change SmTime.trace 0 t = _
    rw [map_zero, MCad.zero_apply]
  obtain ⟨rfl, rfl⟩ := grade.blank rfl rfl (fun t _ => van t) rfl
  rw [drift, eq, map_zero, zero_add]

end

section

wvariable Start Calendar Viewport Airspace.SeaLaw AmbientField.Clockwise HarmonicTransfer.FarApart

lemma Route.photo {x b T} (h : Route x b T) :
    Sep b (stepFee 898.8) ∧ ∃ b', Clocked T b' ∧ Photographed b b' := by
  obtain ⟨r, k⟩ := Calendar.poses h.toFilm h.env
  have all : Focus b Age.life :=
    fun t ht => (phases ht).elim (Start.focus h.toFilm t) (k.focus t)
  have bill (t) (ht : t ∈ Age.life) : Aperture (b t) bowl (stepFee 540) :=
    widen (all t ht) Subset.rfl (min_le_left ..)
  have outer {t} (ht : t ∈ Age.life) : PortObservation.shell ⊆ bowl :=
    fun _ hx => (Viewport.shell t ht hx).1
  have inner {t} (ht : t ∈ cavity) : PortObservation.eye (pole t) ⊆ bowl :=
    fun _ hx => (Viewport.eye t ht hx).1
  refine ⟨?_, r, ?_, {
    exposure := {
      outer := fun _ ht => widen (bill _ ht) (outer ht) le_rfl
      inner := fun _ ht => widen (bill _ (cavity_subset ht)) (inner ht) le_rfl
      rate := fun t ht x hx => k.rate.aperture t ht x
        (union_subset (outer (cavity_subset ht)) (inner ht) hx)
      smooth := k.rate.taylor
    }
    dark := fun _ ht _ => widen (all _ (Ball.I_life ht)) (outer (Ball.I_life ht)) (min_le_right ..)
  }⟩
  · exact sep fun t ht _ hx => ((bill _ ht).sup _ hx.1).trans (by trop [])
  · intro f d hd
    rw [clearSky h hd]
    exact k.clock hd

end

/-! ## Sun and wash -/

open FrameRegistration (Fields FieldsAt Feed)

section

variable [Scale] [p : Params]

/-- Pasting two adjacent clips. -/
lemma join {l m r : Tm} (hl : l ≤ m) (hr : m ≤ r) (f : Fields) :
    MCad.segment l m f + MCad.segment m r f = MCad.segment l r f := by
  apply MCad.ext (X := FieldsAt)
  intro t
  simp only [MCad.add_apply, MCad.segment_apply, mem_Ico]
  rcases lt_or_ge t m with h | h
  · simp [h, h.not_ge, h.trans_le hr]
  · simp [h, h.not_gt, hl.trans h]

variable [Width]

def charge (T : Response) (c : Fields →ₗ[𝓡] Feed.X) : Fields →ₗ[𝓡] Tape :=
  T.toLinearMap.comp (LinearMap.prod 0 (c.prod 0))

def narrowCharge (T : Response) : Fields →ₗ[𝓡] Tape :=
  charge T <| (LinearMap.id.prod 0).prod 0

def wideCharge (T : Response) : Fields →ₗ[𝓡] Tape :=
  charge T ⟨⟨wide, wide_add⟩, wide_smul⟩

end

section

variable [Scale] [p : Params]
variable [Sea] [Weight]

lemma divide (T : Fields →ₗ[𝓡] Tape) (q : ℚ) (a : Fields)
    (h : Earn (cutback q (T (cpowN (p.B q) • a)))) : Earn (T a) := by
  rwa [cutback, map_smul, smul_smul, ← cpowN_add, neg_add_cancel, cpowN_zero, one_smul] at h

variable [Cuts] [Weight.OK]

lemma Earn.add {Y Z} (h : Earn Y) (k : Earn Z) : Earn (Y + Z) :=
  ⟨h.1.add k.1, h.2.add k.2 fun t => zero_le_one.trans (Weight.OK.lo t)⟩

end

section

variable [Scale] [p : Params] [Cuts] [Cuts.OK] [Weight]
variable {a : Fields}

lemma dawn (ha : Sun a) :
    let c := MCad.segment 0 tg a
    Mark c True ∧ EqOn c 0 late := by
  intro c
  have off {t} (ht : tg ≤ t) : c t = 0 := by
    rw [MCad.segment_apply, ite_eq_right (fun h => ht.not_gt h.2)]
  refine ⟨⟨?_, off le_rfl, ?_, fun _ _ ht => off ht.1.le⟩,
    fun _ ht => off (tg_lt_ti.le.trans ht.1)⟩
  · intro t _
    rw [MCad.segment_apply]
    split
    · exact ha.bound t
    · simp
  · intro t ht
    simp [off ht.1.le]

variable [Weight.OK]

omit [Cuts.OK] in
lemma noon (ha : Sun a) :
    let c := cpowN (p.B 894) • MCad.segment tg ti a
    Mark c False ∧ EqOn c 0 late := by
  intro c
  have off {t} (ht : t ∉ Ico tg ti) : c t = 0 := by
    rw [MCad.smul_apply, MCad.segment_apply, ite_eq_right ht, smul_zero]
  refine ⟨⟨?_, ?_, ?_, False.elim⟩, fun _ ht => off (fun h => ht.1.not_gt h.2)⟩
  · intro t ht
    rw [off (fun h => ht.not_ge h.1)]
    simp
  · rw [MCad.smul_apply, MCad.segment_apply, ha.pin, ite_self, smul_zero]
  · intro t ht
    rw [MCad.smul_apply, MCad.segment_apply,
      ite_eq_left (show t ∈ Ico tg ti from ⟨ht.1.le, ht.2⟩),
      norm_smul, norm_cpowN, ← mul_assoc, mul_comm (R13 t),
      ← Weight.OK.graph ht.1.le ht.2]
    exact ha.bound t

end

section

wvariable AmbientField.Trend AmbientField.Visits Pace
  Script Cuts.OK Weight.OK HarmonicTransfer.FarApart
wvariable Start Kiosk PressureCalendar.Captain PressureCalendar.ClearsChart
  PressureCalendar.Dates PressureCalendar.Clears
wvariable Airspace.SeaLaw Reads Viewport
variable {x : FeedIn.X} {b : Tape} {T : Response}

section
wvariable Timed

/-- The weighted sun: pay only weighted input prices in each
graph-test piece. The pin is essential for using the cheap graph
test: the amplified probe must be zero at the switch. -/
lemma Route.sunny [NearlyInternal.ColKernelTheory] {a} (h : Route x b T) (ha : Sun a) :
    Earn (drift T (narrow a)) := by
  let N := narrowCharge T
  change Earn (N a)
  have whole : MCad.segment 0 right a = a := by
    apply MCad.ext (X := FieldsAt)
    intro t
    rw [MCad.segment_apply]
    split
    · rfl
    next ht => exact (ha.off (x := t) fun he => ht ⟨zero_lt_left.le.trans he.1, he.2⟩).symm
  rw [← whole, ← join ti_pos.le ti_right.le,
    ← join tg_pos.le tg_lt_ti.le, ← join ti_lt_tv.le tv_right.le,
    map_add, map_add, map_add]
  refine Earn.add (Earn.add ?_ ?_) (Earn.add ?_ ?_)
  · exact (h.marked (dawn ha).1 (dawn ha).2).dark
  · apply divide N 894
    exact (h.marked (noon ha).1 (noon ha).2).echo
  · apply divide N 890
    obtain ⟨_, fee⟩ := ha.curb _ PressureCalendar.Dates.depth
    exact Deal.curb fee (h.slim le_rfl ti_lt_tv.le tv_right.le fee.ticket)
  · apply divide N 885
    obtain ⟨_, fee⟩ := ha.sleeve _ PressureCalendar.Dates.depth
    exact Deal.sleeve fee (h.slim ti_lt_tv.le tv_right.le le_rfl fee.ticket)

end

/-- A wash may continue arbitrarily. We only need the outward
receipt before the end of the tests, so use causality. -/
lemma Route.drying [HarmColShift] {a} (h : Route x b T) (ha : Washed a) :
    Glow G (drift T (wide a)) posted.outer := by
  let c : Fields := MCad.segment tv right a
  let W := wideCharge T
  have paid : Earn (W c) := by
    apply divide W 885
    obtain ⟨_, fee⟩ := ha.sleeve _ PressureCalendar.Dates.depth
    exact Deal.wash fee (h.wider ti_lt_tv.le tv_right.le right_last.le fee.ticket)
  have cut : EqOn (⇑(a - c)) 0 (Ico 0 right) := by
    intro t ht
    rw [MCad.sub_apply, MCad.segment_apply]
    split
    · exact sub_self _
    next no =>
      have eq : a t = 0 := ha.off (fun hw => no ⟨hw.1, ht.2⟩)
      rw [eq]
      exact sub_self _
  intro t ht
  have e : W (a - c) t = 0 := h.dry cut ⟨zero_lt_left.le.trans ht.1, ht.2⟩
  rw [map_sub, MCad.sub_apply] at e
  change G t * ‖outside (W a) t‖ ≤ _
  rw [Reads.out_congr (sub_eq_zero.mp e)]
  exact paid.2 t ht

end

/-! ## Ash and foam -/

section

wvariable HarmonicTransfer.FarApart Reads Viewport Airspace.SeaLaw

lemma quietAsh {Y : Tape} (h : ∀ t ∈ Age.life, ‖Y t‖ ≤ WakeConstruction.tiny) :
    Take posted Y ∧ Glow 1 Y posted.outer := by
  refine earn (fun _ => le_rfl) ?_ ?_
  · intro t ht x _
    rw [Pi.one_apply, div_one]
    exact ((packet_bound _ x).trans (h _ ht)).trans (by trop [])
  · exact fun t ht x _ => ((packet_bound _ x).trans (h _ (cavity_subset ht))).trans (by trop [])

wvariable Width Cuts.OK

lemma foam {T g a} (hg : ∀ t, 1 ≤ g t) (h : ActivationMemory.Shimmers T) (ha : Foam g a) :
    Take posted (drift T (wide a)) ∧ Glow g (drift T (wide a)) posted.outer := by
  obtain ⟨off, fee⟩ := h g hg a ha
  refine earn hg (fun t _ x _ => (packet_bound _ x).trans ?_)
    (fun t ht x _ => (packet_bound _ x).trans ?_)
  · trop [hg t, fee t]
  · have eof : foamEnd < 1 := by unfold foamEnd; linarith [Cuts.OK.b, margin_pos]
    rw [off (fun hl => eof.not_ge (ht.1.trans hl.2)), Pi.zero_apply, norm_zero]
    trop []

end

/-! ## At a mooring -/

section

variable [Scale] [p : Params]
wvariable AmbientField.Trend AmbientField.Visits Pace
  Script Cuts.OK Weight.OK HarmonicTransfer.FarApart
wvariable Start Kiosk PressureCalendar.Captain PressureCalendar.ClearsChart
  PressureCalendar.Dates PressureCalendar.Clears
wvariable Airspace.SeaLaw Reads Viewport
wvariable Timed Actuator.Ignites Launch
variable [NearlyInternal.ColKernelTheory] [HarmColShift]

lemma Route.receipt {x b T} (route : Route x b T) (foam_fee : ActivationMemory.Shimmers T) {g}
    (accurate : ∀ u, ‖u‖ ≤ 1 →
      ‖cmat g u - RegularStages.Trigger.spark u‖ ≤ Real.exp (- Expo.memOrd)) :
    Moored T g where
  quiet := route.quiet
  ash low h := quietAsh (route.ash low h)
  foam h := (foam (fun _ => le_rfl) foam_fee h).1
  foam_glow h := (foam Weight.OK.lo foam_fee h).2
  air h := Deal.air h (route.wider (ti_lt_tv.trans Tests.tv_fall).le
    (Tests.fall_right.trans right_last).le le_rfl h.ticket)
  fire h := Deal.fire h (route.sing le_rfl Age.good.one_lt_last.le le_rfl h.ticket)
  short h := Deal.short h (route.sing le_rfl Age.good.one_lt_last.le le_rfl h.ticket)
  spray h := Deal.spray h (route.wider (ti_lt_tv.trans tv_lt_tb).le tb_tail.le
    (tail_right.trans right_last).le h.ticket)
  wash := route.drying
  sun := route.sunny
  moon h := (route.mild h).dark
  lion hu := Deal.lion hu (route.cue (Actuator.Ignites.column hu).1.le (accurate _ hu))

end

/-! ## Green invoice -/

open RegularStages

section

wvariable Pace AmbientField.StageMaps ReturnCalibration.Home
  Repinning.Base WakeConstruction.Results HarmonicTransfer.FarApart

/-- A stationary route carries the whole linear response. We
don't need any further details of the green play in order to issue it. -/
lemma route {m} {f : RegularStages.Film} {T}
    (h : OnReed m f T)
    (feed : f.feed.val = ReturnCalibration.dispatch ReturnCalibration.Home.address.1)
    (total : f.main.val = spinOut f + f.burn.val) :
    Route (f.brush.r.val, f.air.r.val) (SmTime.trace f.main.val) T := by
  rw [total, map_add]
  unfold OnReed at h
  rw [feed] at h
  obtain ⟨_, _, _, _, _, a, s, b, -⟩ := h 0
  obtain ⟨hL, hE, -⟩ := WakeConstruction.Results.receipt s
  change WakeConstruction.Light (spinOut f) at hL
  change WakeConstruction.Emits _ (spinOut f) at hE
  have eq : Engine.run.out (f.brush.r.val, f.air.r.val) = f.burn.val := b.val
  refine ⟨⟨b.1, ?_, ?_⟩, ?_, ?_⟩
  · rw [burned, eq]
    intro t ht
    rw [MCad.add_apply, hE t (fun hw => hw.2.not_ge ht.1), zero_add]
  · intro t ht
    have off : SmTime.trace f.burn.val t = 0 :=
      (Pace.timed b).val (fun hw => ht.2.not_ge hw.1)
    rw [MCad.add_apply, off, add_zero]
    apply (hL t).trans
    unfold WakeConstruction.weather WakeConstruction.rate
    split <;> trop []
  · exact (congrArg Prod.snd a.val).symm
  · intro v j e
    obtain ⟨ds, dw, dp, dk, db, ha, hs, hb, hv⟩ := h (v, j, e)
    rw [show AmbientField.trend j = (ds, dw) from ha.vel]
    have he : spun (f.brush.r.val, f.air.r.val) (dk, dw) = SmTime.trace db :=
      congrArg SmTime.trace hb.vel
    exact ⟨dp, dk, (WakeConstruction.Results.receipt hs).2.2,
      hv.trans (by rw [map_add, ← he])⟩

end

public theorem invoice [NearlyInternal.ColKernelTheory] [HarmColShift] :
    WStep
      (AmbientField.Trend AmbientField.Visits Pace Activation.Script
        Cuts.OK Weight.OK HarmonicTransfer.FarApart
        Start Kiosk PressureCalendar.Captain PressureCalendar.ClearsChart
          PressureCalendar.Dates PressureCalendar.Clears
        Airspace.SeaLaw Reads Viewport
        Timed Actuator.Ignites Launch Calendar AmbientField.Clockwise
        ActivationMemory.Clearing RegularStages.Plateau RegularStages.MeterLaw
          FrameRegistration.Stage ReturnCalibration.Script WakeConstruction.Results)
      (: AssayBounds.Invoice) := by
  filter_upwards with p
  intros
  constructor
  intro m f T hv hg h
  have head := Plateau.header hv hg
  have meet := (head.toQuiet.pose hv).trans ReturnCalibration.Script.rest_eq
  have feed : f.feed.val = ReturnCalibration.dispatch ReturnCalibration.Home.address.1 :=
    congrArg (fun z => z.1.1.2) meet
  have total : f.main.val = spinOut f + f.burn.val :=
    (Arrow.At.val hv.main).symm
  have hr := route h feed total
  exact ⟨hr.receipt (ActivationMemory.Clearing.foam hv hg h)
    (fun _ hu => (head.accurate hu).trans (by trop [])), hr.photo⟩

end StableCascade.ProbeEstimates

end

end OAI.MathematicalPhysics.NavierStokes
