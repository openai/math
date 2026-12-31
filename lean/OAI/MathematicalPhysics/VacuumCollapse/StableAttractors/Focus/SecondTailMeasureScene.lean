module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailNotePlot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Health
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailPullEstimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.ChartRoundTrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Sound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Reading the stationary background and logbooks ([V] K)

* Ground geometry for note formulas (`acoustic`).
* Station chord: ready at the ray; the regular lane recoveries
  give the exact note. Thus no error, and the cusp from regular
  data exactly matches the actual cusp.
* Under classical estimates (`Resounds`, the internal ones with
  every lid), slot paths and regular parts are smooth. Hence
  canonical readings from logbooks (`Ground.readable`).

These are the tools for actually initializing the trench and,
thereafter, working with readings by the regular plots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open Veil Tail Aug ER Set Filter Topology Cyl Wedge
open scoped Accelerate

variable {c : Source.Config} {j : Job c} {K : Scale} {G : Gauge} {I : Set ℝ}

/-! ### Ground geometry -/

private theorem axis_dense_core {D : Drum} (h : D.Sound) (t) :
    D.axis t ∈ closure (interior (D.core ∩ D.punct)) := by
  have hc := interior_subset (h.axis_interior_cove t h.tail_pos)
  exact closure_mono (interior_mono (inter_subset_inter_left D.punct inter_subset_right))
    (h.core_thick_punct ⟨hc, (h.core_cove hc).mpr (by simp)⟩)

namespace Ground
variable (h : Ground j)
include h

theorem sturdy : j.D.Sturdy h.deck.nest.sturdy.choose :=
  h.deck.nest.sturdy.choose_spec

theorem tidy : Tidy G j.D := Tidy.const G h.sturdy

theorem axis_mem (t) : X.cons t focus ∈ j.D.wedge := by
  rw [← h.deck.sound.center]; exact h.deck.sound.axis_mem_wedge t

theorem tight : Source.Tight j.box :=
  let s := h.scene.choose_spec
  ⟨s.compact, fun _ hx => (s.packed _ hx).1⟩

theorem core_agrees (q : Chord c) :
    EqOn (q.under j).metric q.metric (j.D.core ∩ j.D.punct) :=
  regPart_eqOn h.sturdy q.metric

variable [c.Ready]

theorem acoustic : j.Acoustic where
  core_agrees := h.core_agrees
  good := h.deck.good.source
  pos := h.deck.good.pos
  data hv t := Ports.base_data h.deck.host.settings.base
    (le_trans (hv.event_mem t) (by norm_num : (0.3:ℝ) ≤ 1))
  dense t := by rw [← h.deck.sound.center]; exact axis_dense_core h.deck.sound t

/-! ### Station note -/

theorem chord_lab : j.chord.lab = j.base.g := h.deck.play_charts.pull_psi_phi le_top j.base.g

theorem chord_play : j.chord.play j = j.base := by
  show {j.base with path := (j.chord.lab, j.base.slots)} = _
  rw [h.chord_lab]

theorem tuned (t) : j.chord.Tuned t := by
  refine ⟨?_, (h.deck.slots t trivial).lower le_top⟩
  have hg := h.deck.host.solves.sol.reg.g _ ⟨_, ⟨h.axis_mem t, trivial⟩, rfl⟩
  exact cAt_pullTen ((h.deck.play_charts.phi_reg _).lower le_top)
    (hg.lower (le_self_add.trans c.arity_one_W))

theorem key_eq (t) : j.key t j.chord = j.chord.pitch t :=
  h.acoustic.key_pitch (h.tuned t)

theorem pitch_ready (t) : (j.chord.pitch t).Ready := by
  have hv := h.deck.play_charts.pose_valid t
  refine ⟨hv, ?_⟩
  rw [(h.tuned t).pitch_value hv, h.chord_lab, ← Chord.ray _ j, h.chord_play]
  exact h.deck.host.solves.sol.ok.temporal _ ⟨_, ⟨h.axis_mem t, trivial⟩, rfl⟩

theorem key_ready (t) : (j.key t j.chord).Ready := h.key_eq t ▸ h.pitch_ready t

theorem audible (t) : j.chord.Audible t := ⟨h.tuned t, h.pitch_ready t⟩

theorem key_error (t) : (j.key t j.chord).error j t = 0 := by
  rw [h.key_eq, ← (h.audible t).error_eq h.acoustic, Chord.error, h.chord_play]
  exact sub_eq_zero.mpr (h.deck.host.solves.sol.slots t trivial).deriv

theorem stamp_cusp (x : Pt) : (j.stamp x j.chord).cusp (X.tail x) = j.chord.cusp j x := by
  rw [h.acoustic.stamp_note (h.tuned _) h.deck.good.profile,
    (h.tuned _).note_cusp (h.deck.play_charts.pose_valid _)]

/-! ### Initial chord -/

theorem chord_tame : Chord.Tame j G I j.chord where
  support := Ev.all fun hx => h.cover hx
  profile := (h.deck.nominal G).profile
  slots t _ := (h.deck.clear G).slots t
  metric := (Pull.dressed h.deck).1

theorem station_periodic : j.chord.Periodic j :=
  ⟨h.deck.pull_periodic, h.deck.host.solves.periodic.slots⟩

theorem chord_tail : WSmooth G j.D I 1 (order c) (j.chord.metric - j.chord.cusp j) := by
  have e : j.chord.cusp j = Pull.dress j.base j.base.cusp := by
    funext x
    rw [Chord.cusp, h.chord_play]
    exact (Pull.bi_apply ..).symm
  rw [e]
  exact (Pull.dressed h.deck).2

end Ground

/-! ### Reading the chords distributed at a world stage -/

theorem lid_past (hi : Lid I) : Ev (Past I) := by
  rcases hi with rfl | ⟨l, rfl⟩
  · exact Ev.all Past.univ
  · exact Ev.all (Past.Iio _)

namespace Chord

theorem Tame.sym_under {q : ℋ (Chord c)} (h : Tame j G I q)
    (hg : Ground j) (hi : Lid I) (x : ℋ Pt) (hx : Ev (x 0 ∈ I)) :
    G.Sym ⊤ (q.under j).metric x 1 1 :=
  h.metric.sym_regPart hg.tidy (lid_past hi) (Envelope.one G le_rfl _) x hx

/-- The classical estimates. -/
abbrev Resounds (q : Chord c) (j : Job c) := ClassicalTests (Tame j) q

namespace Resounds
variable {q : Chord c} (h : q.Resounds j)
include h

theorem slots (t) : CAt ⊤ q.slots t :=
  ((h (t+1)).slots t (Ev.all (lt_add_one t))).uc.cAt

theorem valid (hg : Ground j) : Source.Valid q.profile :=
  Source.Valid.mk' hg.tight (fun x => ((h 0).profile x).uc.cAt)
    (Ev.const_iff.mp (h 0).support)

theorem reg (hg : Ground j) (x) : CAt ⊤ (q.under j).metric x :=
  ((h (x 0+1)).sym_under hg (.inr ⟨_, rfl⟩) x (Ev.all (lt_add_one (x 0)))).uc.cAt

theorem smooth (hg : Ground j) : COn ⊤ q.metric j.arena := fun x hx =>
  ((h (x 0+1)).metric.ucAt (Ev.all hg.deck.sound) (Ev.all ⟨lt_add_one (x 0), hx⟩)).cAt

theorem clear (hg : Ground j) : (q.under j).Clear :=
  ⟨fun t => ⟨(h.reg hg _).lower le_top, (h.slots t).lower le_top⟩, h.valid hg⟩

end Resounds

/-- Smoothness requirements in `Apt` are automatic. -/
theorem apt {q : ℋ (Chord c)} (hg : Ground j) (h : Both K (Tame j) q) : Apt j K q := by
  have he : Ev (q.Resounds j) := h.classic
  exact ⟨h, he.mono fun e => e.smooth hg,
    he.mono fun e _ _ => (e.valid hg).reg _,
    he.mono fun e _ _ => e.slots _⟩

end Chord

variable {z : Tick} {b : ℋ (Logbook c)}

theorem ev_le {p : ℋ (Tick → Prop)} (h : ∀ t ≤ z, Ev (p t)) :
    Ev (∀ t ≤ z, p t) :=
  eventually_all_finite (Set.finite_Iic z) |>.mpr h

theorem ev_lt {p : ℋ (Tick → Prop)} (h : ∀ t < z, Ev (p t)) :
    Ev (∀ t < z, p t) :=
  eventually_all_finite (Set.finite_Iio z) |>.mpr h

/-- Classical bounds and station initialization suffice to read coefficients. -/
theorem Ground.readable [c.Ready] (hg : Ground j) {b : Logbook c}
    (he : b.chord 0 = j.chord) (ha : ∀ t ≤ z, (b.chord t).Resounds j) :
    b.Readable j z :=
  ⟨hg.acoustic, fun t => he.symm ▸ hg.key_ready t, fun t ht => (ha t ht).clear hg⟩

theorem ev_quiet {p : Tick → Prop}
    (hq : ∀ t ≤ z, p t → Ev (b.chord t = 0)) :
    Ev (∀ t ≤ z, p t → b.chord t = 0) :=
  ev_le fun t ht => Ev.imp_iff.mpr fun h => hq t ht (Ev.const_iff.mp h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
