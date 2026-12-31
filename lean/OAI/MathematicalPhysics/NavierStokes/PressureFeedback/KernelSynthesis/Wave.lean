module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Theory
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Glue


open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.KernelSynthesis
open AsymptoticField Set PlaneKinematics PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale] [p : Params]

/-- Early/late according to track speed. -/
inductive Speed
  | low | high
deriving DecidableEq

/-- Clock width for jet estimates. -/
def resolution : Speed → ℝ
  | .low => Chart.H ^ 2 / slow 207.8
  | .high => swift (-1.01)

/-- Required separation between source wave and signal window
(clock units). -/
def reach : Speed → 𝓡
  | .low => cpowN (2 * p.B 525 - p.S 207.9)
  | .high => gap 699

abbrev length := Chart.H ^ 2 * slow 207.985

/-! ### Workspace and directions -/

namespace Lift

/-- Axis domain for waveforms. -/
abbrev axis (c : Chart) : Set Event := univ ×ˢ c.U

/-- Direction set on the patch for pricing the given geometry. -/
abbrev strong := steps 0.01 800.24

def band (r : ℝ) := {z : 𝓡 | ‖z‖ ≤ r}

omit p in
lemma zero_band {r} (h : 0 ≤ r) : 0 ∈ band r :=
  (norm_zero (E := 𝓡)).trans_le h

lemma resolution_pos [Separated p] (v) : 0 < resolution v := by cases v <;> tfast

end Lift

open Lift

/-- Spatial directions for coefficients (also for waveforms). -/
abbrev tight := steps 0.977 800.9

/-- Spatial directions for masks. -/
abbrev coarse := steps 0.92 800.6

/-- Final clock-workspace directions. -/
abbrev axes (v : Speed) := band (resolution v) ×ˢ tight

section

variable [Separated p]

lemma tight_coarse : tight ⊆ coarse := steps_subset (by tfast) (by tfast)
lemma coarse_strong : coarse ⊆ strong := steps_subset (by tfast) (by tfast)
lemma tight_strong : tight ⊆ strong := tight_coarse.trans coarse_strong

lemma axes_id (v) (y : Event) : PositiveOrderJetBound (axes v) (fun z => z) y (axes v) :=
  .id ⟨zero_band (resolution_pos v).le, steps_zero⟩ Subset.rfl

lemma lab (v : Speed) (y) :
    PositiveOrderJetBound (axes v) (fun z => z.2) y tight :=
  (axes_id v y).clm (ContinuousLinearMap.snd ..) (fun _ h => h.2)

lemma lab_time (v : Speed) (y) :
    CJetOffset (axes v) (fun z => z.1) y (resolution v) :=
  ((axes_id v y).clm
    (R := band (resolution v)) (ContinuousLinearMap.fst ..)
    (fun _ h => h.1)).toOffset (resolution_pos v).le

lemma coarse_smul {a : 𝓡} (ha : ‖a‖ ≤ high 0.9) {w} (hw : w ∈ coarse) : a • w ∈ strong :=
  ⟨(norm_smul_le_of_le ha hw.1).trans (by tfast),
    (norm_smul_le_of_le ha hw.2).trans (by tfast)⟩

/-- Strong spatial price to the smaller directions used for masks
and coefficients. Gives a small height of movement. -/
abbrev clear := high (-0.03)

lemma slight {f : AsymptoticVector3 → 𝓡} {x} (hf : JetBound strong f x (high 0.84)) :
    CJetOffset coarse f x clear := by
  let a := cpowN (p.B 800 * 0.9)
  have n : ‖a‖ = high 0.9 := norm_cpowN _
  exact (hf.toOffset.shrink (cpowN_pos _).ne' coarse_strong (fun _ => coarse_smul n.le)).mono
    (by rw [n]; tfast)

end

/-! ### Waveform interface -/

namespace Chart
variable (c : Chart)

/-- Clock workspace. -/
abbrev axesBox (speed : Speed) : Box Event := Box.jet (axis c) (KernelSynthesis.axes speed)

/-- Region of clock activity allowed for this component. -/
structure Air (k : Fin 2) (x : AsymptoticVector3) (speed : Speed) (z : 𝓡) : Prop where
  length : ‖z - c.clock k x (hand 0)‖ ≤ length
  start : c.clock k x (hand (-11)) ≤ z
  high : speed = .high → c.clock k x (hand 5) ≤ z

/-- Scalar pickup functional (first variation of a clock integral). -/
def pick (k : Fin 2) (x : AsymptoticVector3) (s : Bool)
    (w : 𝓡 → 𝓡) (m : 𝓡 → AsymptoticMatrix3) : 𝓡 :=
  let v t := (c.tri k (t, x)).dshape (m t)
  intervalIntegral c.launch finish fun t =>
    (v t).D * w (c.clock k x t) +
      (c.g k x t).D * (deriv w (c.clock k x t) * Shape.clock v (c.tip s) t)

end Chart

variable {J : Type}

/-- Clock axis data for one side (sensor or actuator). -/
abbrev Wave (J : Type) := Fin 2 → Speed → J → FieldOn 𝓡

namespace Wave
variable (W : Wave J) (c : Chart) (s : Bool) (f : J → 𝓡)
variable (M : J → FieldOn AsymptoticMatrix3)

/-- Total waveform (after adding slots on both tracks). -/
def wave (k : Fin 2) (j : J) (x : AsymptoticVector3) (z : 𝓡) :=
  W k .low j (z, x) + W k .high j (z, x)

def test (j : J) (x : AsymptoticVector3) (m : 𝓡 → AsymptoticMatrix3) :=
  ∑ k : Fin 2, c.pick k x s (W.wave k j x) m

variable [Index J]

/-- The waveform programs target `M`, with focus times `f`; sensor (`s=false`) has support
before the focus, actuator (`s=true`) after. Timing includes slack (in clock units). -/
structure OK : Prop where
  bill : ∀ k speed, Bill (c.axesBox speed) (W k speed) (cost 800.3)
  support : ∀ k speed j, ∀ x ∈ c.U, ∀ z, W k speed j (z, x) ≠ 0 →
    c.Air k x speed z ∧
    (s = false → z + reach speed ≤ c.clock k x (f j - gap 698)) ∧
    (s = true → c.clock k x (f j + gap 698) + reach speed ≤ z)
  density : ∀ x ∈ c.U, Cast.Side c x start (fun j t => M j (t, x))
  /-- Pickup identity against probes, i.e., linearized measurement has density M. -/
  exact : ∀ j, ∀ x ∈ c.U, ∀ m, Probe c start m →
    W.test c s j x m = intervalIntegral start finish (fun t => contract (M j (t, x)) (m t))
  /-- Early sensor extension is slow: it kills probes localized to a beat. -/
  kill : s = false → ∀ l, Wake c l → ∀ j, ∀ x ∈ c.U, ∀ m m₀,
    Probe c l.a m → (∀ t ∈ Icc l.b finish, m t = 0) →
    l.Beat m₀ → EqOn m m₀ l.span → W.test c s j x m = 0

end Wave

namespace Lift

open Chart

/-! ### Playback times -/

/-- Left edge. -/
def lo := hand (-11)

/-- Playback parts are zero through this time. -/
def mute := hand (-10)

/-- Both sides' plane STF inputs vanish on this final strip. -/
def tail := finish - gap 680.9

/-- Playback parts (in time) are constant from here. -/
def rest : Speed → 𝓡
  | .low => hand 8
  | .high => tail

/-- Right edge. -/
def cap : Speed → 𝓡
  | .low => hand 11
  | .high => finish - gap 680.95

def run (v) := Icc lo (cap v)

lemma dwell_wide : dwell ⊆ wide :=
  Icc_subset_Icc_right (hand_lt_finish (by tfast)).le

lemma tick_dwell {z : 𝓡} (l : -12 ≤ z) (h : z ≤ 12) : hand z ∈ dwell :=
  ⟨hand_mono l, hand_mono h⟩

lemma lo_wide : lo ∈ wide := dwell_wide (tick_dwell (by norm_num) (by norm_num))

lemma lo_lt_mute : lo < mute := hand_strictMono (by norm_num)

lemma mute_lt_start : mute < start := hand_strictMono (by norm_num)

lemma start_lt_hand0 : start < hand 0 := hand_strictMono (by norm_num)

lemma hand0_wide : hand 0 ∈ wide := dwell_wide (tick_dwell (by norm_num) (by norm_num))

lemma slow_dwell : run .low ⊆ dwell :=
  Icc_subset_Icc lo_wide.1 (hand_mono (by norm_num : (11 : 𝓡) ≤ 12))

section

variable [Separated p]

lemma dwell_lt_tail : hand 12 < tail := by
  have ht : hand 12 < 1 / 2 := (hand_bounds (by tfast)).2.trans (by norm_num)
  have g : gap 680.9 < 1 / 2 := by tfast
  exact lt_sub_iff_add_lt.mpr ((add_lt_add ht g).trans
    ((add_halves (1 : 𝓡)).trans_lt HarmonicTransfer.Slot.one_lt_last))

lemma rest_lt_cap (v) : rest v < cap v := by
  cases v
  · exact hand_strictMono (by norm_num)
  · exact sub_lt_sub_left (by tfast) _

lemma hand0_lt_rest (v) : hand 0 < rest v := by
  cases v
  · exact hand_strictMono (by norm_num)
  · exact (hand_strictMono (by norm_num : (0 : 𝓡) < 12)).trans dwell_lt_tail

lemma hand0_run (v) : hand 0 ∈ run v :=
  ⟨(lo_lt_mute.trans (mute_lt_start.trans start_lt_hand0)).le,
    ((hand0_lt_rest v).trans (rest_lt_cap v)).le⟩

lemma lo_lt_cap (v) : lo < cap v :=
  (hand0_run v).1.trans_lt ((hand0_lt_rest v).trans (rest_lt_cap v))

lemma cap_run (v) : cap v ∈ run v :=
  right_mem_Icc.mpr (lo_lt_cap v).le

lemma lo_run (v) : lo ∈ run v :=
  left_mem_Icc.mpr (lo_lt_cap v).le

omit [Separated p] in
lemma cap_lt_finish (v) : cap v < finish := by
  cases v
  · exact hand_lt_finish (by tfast)
  · exact sub_lt_self _ (cpowN_pos _)

omit [Separated p] in
lemma run_wide (v) : run v ⊆ wide :=
  Icc_subset_Icc lo_wide.1 (cap_lt_finish v).le

lemma cap_wide (v) : cap v ∈ wide := run_wide v (cap_run v)

end

/-! ### Stage and collar

For all geometric pricing we stay within a common regular time
collar `I`. Working on an open collar accommodates the derivatives
at tape endpoints.
-/

abbrev board (c : Chart) (I : Set 𝓡) : Board := ⟨I, c.U⟩

structure Stage (c : Chart) (I : Set 𝓡) : Prop extends c.Patch, c.Motion where
  openI : OpenRep I
  interval : I.OrdConnected
  tape_mem : c.tape ⊆ I
  regular : ∀ k, RegularOn (c.lit k) (I ×ˢ c.U)

variable {c : Chart}

omit p in
lemma trim {a b : 𝓡} {S : Set 𝓡} (ab : a ≤ b) (o : IsOpen S) (h : Icc a b ⊆ S) :
    ∃ I, OpenRep I ∧ I.OrdConnected ∧ Icc a b ⊆ I ∧ I ⊆ S := by
  obtain ⟨u, v, hu, hv, s⟩ := widen_Icc o ab h
  exact ⟨Ioo u v, .Ioo .., ordConnected_Ioo, Icc_subset_Ioo hu hv, s⟩

theorem stage (hp : c.Patch) (hm : c.Motion) : ∃ I, Stage c I := by
  obtain ⟨I, oI, _, sI, r⟩ := (hm.lit 0).run
  obtain ⟨J, oJ, _, sJ, q⟩ := (hm.lit 1).run
  have order : c.launch ≤ finish :=
    (le_add_of_nonneg_right margin_pos.le).trans (hm.lead.trans finish_wide.1)
  obtain ⟨K, o, int, s, sub⟩ := trim order (oI.inter oJ) (subset_inter sI sJ)
  refine ⟨K, hp, hm, o, int, s, fun k => ?_⟩
  fin_cases k
  · exact r.mono (prod_mono (sub.trans inter_subset_left) Subset.rfl)
  · exact q.mono (prod_mono (sub.trans inter_subset_right) Subset.rfl)

variable {I : Set 𝓡}

namespace Stage

variable (h : Stage c I)
include h

lemma open_board : IsOpen (I ×ˢ c.U) := h.openI.isOpen.prod h.openU.isOpen

lemma launch_lt : c.launch < hand (-12) :=
  (lt_add_of_pos_right _ margin_pos).trans_le h.lead

lemma wide_tape : wide ⊆ c.tape := Icc_subset_Icc_left h.launch_lt.le

lemma wide_mem : wide ⊆ I := h.wide_tape.trans h.tape_mem

lemma span_tape : span ⊆ c.tape := span_wide.trans h.wide_tape

lemma order : c.launch ≤ finish := (h.wide_tape finish_wide).1

lemma start_tape : start ∈ c.tape := h.wide_tape start_wide

lemma finish_tape : finish ∈ c.tape := h.wide_tape finish_wide

lemma launch_tape : c.launch ∈ c.tape := left_mem_Icc.mpr h.order

lemma small {t} (ht : t ∈ c.tape) : ‖t‖ ≤ 1 := by
  rcases le_total 0 t with l | l
  · exact (AsymptoticField.norm_mono l ht.2).trans_eq HarmonicTransfer.Slot.norm_last
  · simpa using (AsymptoticField.norm_mono (neg_nonneg.mpr l) (neg_le_neg ht.1)).trans
      (by simpa using h.unit)

end Stage

/-! ### Drum regimes -/

/-- Time radius for mixed jets. -/
def pulse : Speed → ℝ
  | .low => (slow 207.96)⁻¹
  | .high => (cost 698.1)⁻¹

/-- A drum with the temporal price only during a core interval. -/
structure Belt where
  span : Set 𝓡
  core : Set 𝓡
  speed : Speed

namespace Belt

variable (b : Belt)

abbrev time := band (pulse b.speed)

def pace (t : 𝓡) := {z | t ∈ b.core ∧ z ∈ b.time}

def drum (space : Set AsymptoticVector3) := Drum.temp b.span b.pace space ∅ 0

abbrev box (c : Chart) (I : Set 𝓡) (space : Set AsymptoticVector3) :=
  (b.drum space).box (board c I)

structure OK (c : Chart) : Prop where
  span : b.span ⊆ c.tape
  ord : b.span.OrdConnected
  fit : ∀ t ∈ b.core, ∀ d ∈ b.time, t + d ∈ b.span
  disc : ∀ k, ∀ x ∈ c.U, ∀ t ∈ b.core, ∀ d ∈ b.time,
    Disc fun z => c.lit k (t + z * d, x)

end Belt

/-- Price through wide, temporal width on the run. -/
def playback (v : Speed) : Belt := ⟨wide, run v, v⟩

/-- Price through the full tape, temporal width on an early interval (to cover
any low beat). -/
def session (c : Chart) : Belt :=
  ⟨c.tape, Icc (c.launch + margin) (hand (-1)), .low⟩

omit [Scale] in
lemma pulse_pos (v) : 0 < pulse v := by
  cases v <;> exact inv_pos.mpr (Real.exp_pos _)

lemma Belt.OK.core {b : Belt} (h : b.OK c) : b.core ⊆ b.span :=
  fun t ht => add_zero t ▸ h.fit _ ht 0 (zero_band (pulse_pos _).le)

omit p in
lemma rail_fit_right {t d a g : 𝓡} (hg : 0 ≤ g) (h : t + g ≤ a)
    (hd : ‖d‖ < ‖g‖) : t + d ≤ a :=
  le_trans (add_le_add le_rfl (le_of_not_ge fun e => hd.not_ge (AsymptoticField.norm_mono hg e))) h

omit p in
private lemma rail_fit_left {t d a g : 𝓡} (hg : 0 ≤ g) (h : a + g ≤ t)
    (hd : ‖d‖ < ‖g‖) : a ≤ t + d := by
  rw [← sub_le_iff_le_add, sub_eq_add_neg]
  exact rail_fit_right hg h ((norm_neg _).trans_lt hd)

variable [Separated p]

lemma pulse_margin (v) : pulse v < ‖margin‖ := by
  cases v <;> tfast

lemma pulse_unit (v) : pulse v ≤ 1 := ((pulse_margin v).trans margin_norm_lt).le

lemma pulse_low : pulse .low ≤ (slow 207.98)⁻¹ := by tfast

namespace Stage

variable (h : Stage c I)
include h

lemma playback_OK (v) : (playback v).OK c := by
  refine ⟨h.wide_tape, ordConnected_Icc, ?_, ?_⟩
  · intro t ht d hd
    have hd' := lt_of_le_of_lt hd (pulse_margin v)
    refine ⟨rail_fit_left margin_pos.le ((hand_next _).trans_le
        ((hand_mono (by norm_num)).trans ht.1)) hd', ?_⟩
    cases v
    · have later : cap .low + margin ≤ finish := by
        show hand 11 + _ ≤ _
        rw [hand_next, show (11 + 1 : 𝓡) = 12 by norm_num]
        exact (hand_lt_finish (by tfast)).le
      exact rail_fit_right margin_pos.le ((add_le_add ht.2 le_rfl).trans later) hd'
    · exact rail_fit_right (cpowN_pos _).le (le_sub_iff_add_le.mp ht.2)
        (lt_of_le_of_lt hd (by tfast))
  · intro k x hx t ht d hd
    have tw := run_wide v ht
    cases v
    · exact (h.lit k).temporal x hx t
        ⟨h.lead.trans tw.1, (slow_dwell ht).2⟩ d (le_trans hd pulse_low)
    · exact (h.lit k).late x hx t
        ⟨tw.1, ht.2.trans (sub_le_sub le_rfl (by tfast))⟩ d
        (le_trans hd (by tfast))

lemma session_OK : (session c).OK c := by
  refine ⟨Subset.rfl, ordConnected_Icc, ?_, ?_⟩
  · intro t ht d hd
    have hd' := lt_of_le_of_lt hd (pulse_margin .low)
    have next : hand (-1) + margin ≤ finish := by
      rw [hand_next, neg_add_cancel]
      exact hand0_wide.2
    exact ⟨rail_fit_left margin_pos.le ht.1 hd',
      rail_fit_right margin_pos.le ((add_le_add ht.2 le_rfl).trans next) hd'⟩
  · intro k x hx t ht d hd
    exact (h.lit k).temporal x hx t ⟨ht.1, ht.2.trans (hand_mono (by norm_num))⟩ d
      (le_trans hd pulse_low)

lemma drum_OK {b : Belt} (hb : b.OK c) (space) :
    (b.drum space).OK (board c I) :=
  ⟨hb.ord, hb.span.trans h.tape_mem, fun _ ht => h.small (hb.span ht),
    fun _ _ _ hd => le_trans hd.2 (pulse_unit _)⟩

end Stage

lemma playback_pace (v) (t) : (playback v).pace t ⊆ finalPace t := by
  rintro d ⟨ht, hd⟩
  cases v
  · exact .inl ⟨(slow_dwell ht).2.trans (hand_mono (by norm_num)),
      le_trans hd (pulse_margin _).le⟩
  · exact .inr (.inr ⟨ht.2.trans (sub_le_sub le_rfl (by tfast)), le_trans hd (by tfast)⟩)

/-! ### Focus gaps

Ordering guards for wave components against a reading window
around the focus. On the low track we stop much earlier, getting
a much bigger clock gap entirely inside the dwell.
-/

variable {f : 𝓡}

lemma before_focus (hf : f ∈ focusRange) :
    hand 12 < f - gap 697 := by
  refine lt_sub_iff_add_lt.mpr ((add_lt_add_right (by tfast : gap 697 < margin) _).trans_le ?_)
  rw [hand_next]
  exact (hand_mono (by norm_num)).trans hf.1

lemma focus_lt_tail (hf : f ∈ focusRange) : f < tail :=
  hf.2.trans_lt (sub_lt_sub_left (by tfast) _)

lemma tail_wide : tail ∈ wide :=
  ⟨(hand_mono (by norm_num)).trans dwell_lt_tail.le,
    sub_le_self _ (cpowN_pos _).le⟩

omit [Separated p] in
lemma before_lt_focus (f : 𝓡) : f - gap 697 < f :=
  sub_lt_self _ (cpowN_pos _)

lemma before_wide (hf : f ∈ focusRange) : f - gap 697 ∈ wide :=
  ⟨(hand_mono (by norm_num)).trans (before_focus hf).le,
    ((before_lt_focus f).trans (focus_lt_tail hf)).le.trans tail_wide.2⟩

lemma after_wide (hf : f ∈ focusRange) : f + gap 697 ∈ wide :=
  ⟨(hand_mono (by norm_num)).trans (hf.1.trans (lt_add_of_pos_right _ (cpowN_pos _)).le),
    (add_le_add le_rfl (by tfast)).trans (le_sub_iff_add_le.mp hf.2)⟩

omit [Separated p] in
lemma guard_order (f : 𝓡) : f - gap 698 ≤ f + gap 698 :=
  sub_le_self _ (cpowN_pos _).le |>.trans
    (le_add_of_nonneg_right (cpowN_pos _).le)

lemma guard_left (f : 𝓡) : f - gap 697 ≤ f - gap 698 :=
  sub_le_sub le_rfl (by tfast)

lemma guard_right (f : 𝓡) : f + gap 698 ≤ f + gap 697 :=
  add_le_add le_rfl (by tfast)

lemma guard_wide (hf : f ∈ focusRange) :
    f - gap 698 ∈ wide ∧ f + gap 698 ∈ wide :=
  have l := (before_wide hf).1.trans (guard_left f)
  have r := (guard_right f).trans (after_wide hf).2
  ⟨⟨l, (guard_order f).trans r⟩, ⟨l.trans (guard_order f), r⟩⟩

end Lift
end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
