module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Glass.Ticket
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Alignment
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.AtlasLight
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Ride
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.ApertureScript
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Seed


open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Glass

section
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Estimates FastMatrix
open PlaneKinematics Sharp KernelSynthesis PressureLaw

variable [p : Params]

open Cadence Atlas Loom

/-! ## Geometry convention -/

lemma to_kp (q : ℝ) : boost q = kp q :=
  congrArg Real.exp (mul_comm _ _)

variable [Scale]

open Trip GramTriple MovingDomain in
lemma plate_lift [Trip] {b : Beam} {t} (he : b.e ⬝ᵥ b.e = 1)
    {m} (s : LeadingFrame.Shape (R t) (tall (R t)) m m (b.F t))
    (a : ‖b.A t‖ ≤ m) : b.Plate t m := by
  have hor := (horizontal_max (b.F t) he 0).trans_le
    (max_le (s.hor 0 (by decide)) (s.hor 1 (by decide)))
  constructor
  · exact le_trans (le_max_left ..) hor
  · exact le_trans (le_max_right ..) hor
  · rw [← cross_anticomm, norm_neg, Beam.tri, push_x, mount_x, ← horizontal_cross _ he]
    exact s.wedge
  · rw [Beam.tri, ← vertical_axis, ← to_kp]
    exact s.ver
  · exact a

/-! ## Reading the itinerary -/

wvariable Depth₂ GridOK

abbrev walk := dipped t2.m

omit [GridOK] in
lemma top_bound (t) : walk t ≤ kp 0.55 :=
  ((Depth₂.line false).ceiling le_rfl t).trans_eq (Depth₂.endR.trans (to_kp 0.55))

lemma initial : walk (t2.start t2.m) = kp 0.55 :=
  le_antisymm (top_bound _)
    ((to_kp _).symm.trans_le (through_t2 le_rfl
      (PortEnvironment.toGate.mpr (.le (GridOK.timed₂.laws.start_lt le_rfl).le))))

wvariable Calendar Routes Depth₁

lemma via (j : ℕ) (h : j ≤ t1.m) : walk (t1.gate j) = R₁ j :=
  (dipped_J le_rfl (gate_J h)).trans (depth_gate le_rfl h)

wvariable HarmonicTransfer.FarApart

lemma castoff : walk (t1.gate nodeB) ∈ Icc (spn 4) (spn 4.001) := by
  rw [via _ GridOK.b.lt.le]
  exact ⟨by trop [GridOK.b.lo], by trop [GridOK.b.hi]⟩

wvariable HarmonicTransfer.BufferedCylinder.Dates

lemma rest {t} (ht : t ∈ Chart.dwell) :
    walk t ∈ Icc Chart.H (Chart.H * slow 260) := by
  have zero : hand 0 ∈ Chart.dwell := ⟨hand_mono (by norm_num), hand_mono (by norm_num)⟩
  have close : ‖t - t1.gate nodeH‖ < collar := by
    rw [show t1.gate nodeH = 0.30 from HarmonicTransfer.BufferedCylinder.Dates.gate_mark, ← hand_zero]
    apply (col_span (uIcc_subset_uIcc (Icc_subset_uIcc zero) (Icc_subset_uIcc ht))).trans_lt
    rw [hand_sub, show (12 : 𝓡) - -12 = 24 by norm_num]
    tfast
  have eq : walk t = R₁ nodeH :=
    ((Depth₂.line false).nearby le_rfl close).trans (via _ GridOK.h.lt.le)
  rw [eq]
  exact ⟨GridOK.h.lo, GridOK.h.hi.trans (by tfast)⟩

wvariable DipOrder

/-- Use the short sleeve screen as the itinerary. -/
local instance itinerary : Trip where
  road := LaunchDepth.Track.screen t2 t2.m
  R := walk
  launch := t2.start t2.m
  turn := dipTurn
  crest := dipEnd
  gate := t1.gate nodeB
  open_road := (LaunchDepth.Track.open_screen t2 _).isOpen
  ord := LaunchDepth.Track.ord_screen t2 _
  launch_mem := start_screen le_rfl
  finish_mem := by
    have h := gateB_reset.trans (hand_lt_finish (by simp))
    exact ⟨Ports.last_mem_hours, PortEnvironment.path.mpr (.le ((start_lt_turn le_rfl).trans h).le)⟩
  unit _ ht := Ports.norm_hours ht.1
  launch_le := ((start_neck le_rfl).trans (DipOrder.start.trans DipOrder.turn)).le
  turn_le := DipOrder.stop.le
  crest_le := le_of_not_ge fun h =>
    ((dip_floor le_rfl h).trans castoff.2).not_gt (by tfast)
  gate_le := (gateB_hand (by rw [norm_neg, norm_ofNat_col])).le
  lead := by
    have e := gateB_hand (by rw [norm_neg, norm_ofNat_col] : ‖(-13 : 𝓡)‖ ≤ 1)
    rw [show (-12 : 𝓡) = -13 + 1 by norm_num, ← hand_next]
    exact add_le_add ((start_lt_turn le_rfl).trans e).le le_rfl
  short := gateB_short
  range t := ⟨one_dipped le_rfl t, top_bound t⟩
  enter := initial
  down := Depth₂.down _
  park := Depth₂.dip le_rfl
  up := Depth₂.up le_rfl
  top := (dip_split le_rfl).trans (to_kp _)
  tail := Depth₂.tail _
  late := castoff
  dwell _ := rest
  visits := by
    intro t s h d hd
    obtain ⟨a, b, ab, sub, len, price⟩ := Depth₂.visits₂ false le_rfl h d hd
    rw [Real.exp_neg] at len
    refine ⟨a, b, ab, sub, len, fun u hu => ⟨(price u hu).1, ?_⟩⟩
    have fd : 1 ≤ d := (le_min (one_dipped le_rfl _) (one_dipped le_rfl _)).trans hd.1
    exact (price u hu).2.trans (by trop [fd])

open Trip FinalInsertion MovingDomain

/-! ## Port islands -/

wvariable FinalInsertion.Collars VorticityClearance.Cleared
  LaunchLabels.Address HarmonicTransfer.Material.Farm

/-- Port island. Use `shortPose`; this agrees with the theater by ScreenOK. -/
def port (i : Sharp.Port) : Studio :=
  ⟨(station i).U, (station i).collar, (station i).e,
    MovingDomain.frame shortPose, MovingDomain.strainY shortPose⟩

section
wvariable ScreenOK Lights

lemma maps (i : Sharp.Port) : (port i).Maps (scene i) where
  patch := subset_rfl
  domain := subset_rfl
  launch := rfl
  depth := rfl
  e := rfl
  short x := by
    change (fun t => MovingDomain.frame Screen.short (t, x)) = _
    rw [ScreenOK.short]; rfl
  late :=
    have r := Lights.ready (station i)
    r.late.trans r.ok.sub'
  after := inter_subset_right
  night := (Lights.ready (station i)).ok.sub'
  moon _ _ h := ⟨h.1.2, h.2.1.2, by simpa [PortEnvironment.Era.low, Real.exp_neg] using h.2.2⟩

end

/-! ### Short-path geometry -/

wvariable FinalInsertion.StationLaw Premium

variable {i : Sharp.Port} {x : AsymptoticVector3}

abbrev ray (i x) := (port i).o x

open GramTriple
variable {t : 𝓡}

/-- Single beam on the short pose. -/
lemma launched (hx : x ∈ (port i).U) : (ray i x).TruePath :=
  let F := Atlas.path shortPose x
  have r := Station.red (s := station i) hx
  have s : Atlas.Signal t2.m F := Premium.short.flag.lane x r
  have u : (ray i x).e ⬝ᵥ (ray i x).e = 1 := StationLaw.unit _
  have plate {t m} (g : Standard t2.m F t m) : (ray i x).Plate t m := plate_lift u g.toShape g.strain
  { unit := u
    steady := ⟨s.receipt.reg.fst, s.receipt.det⟩
    deriv t ht := by
      change HasDerivAt _ ((F t).2 * (F t).1⁻¹ * (F t).1) t
      rw [Matrix.nonsing_inv_mul_cancel_right _ _ (by rw [s.receipt.det t ht]; exact isUnit_one)]
      exact s.receipt.deriv t ht
    day t ht := plate (s.receipt.point ht (PortEnvironment.Launch.Strip.dial_ok.clock.zero ht.1))
    chill t ht d := plate (s.faster t ht (d.trans (dipped_le _ _)))
    first t ht e := by
      rw [Beam.tri, ← vertical_axis]
      exact Premium.strong.vertical ht e r }

lemma tape_reg :
    RegularOn (Geo.reel shortPose) (port i).script :=
  Premium.strong.reg.mono fun _ h => ⟨h.1, Station.red (s := station i) h.2⟩

lemma film_reg : RegularOn (port i).F (port i).script := tape_reg.fst

lemma strain_reg : RegularOn (port i).A (port i).script :=
  tape_reg.snd.matMul (film_reg.matInv fun _ h => ne_zero_of_eq_one ((launched h.2).steady.det _ h.1))

/-! ### Spatial width -/

lemma paint_site (ht : t ∈ road) {s} (w : Sweep (port i).U .lamp s) :
    Disc (fun z => (port i).F (t, s.atZ z)) ∧ Disc (fun z => (port i).A (t, s.atZ z)) := by
  let f := MovingDomain.freeze (Geo.reel shortPose) t
  have jet (x) (h : x ∈ (port i).U) :
      JetBound (WindingPlacement.window fineX (boost (-2.1))) f x (big 356 / boost (-2.1)) :=
    have r := Station.red (s := station i) h
    have ink := Premium.ink (t, x) ⟨ht, r.1⟩ (.inl r.2)
    grid_freeze (ink.look (by tfast) (by tfast) le_rfl)
  have v : s.v ∈ WindingPlacement.window fineX (boost (-2.1)) :=
    ⟨(norm_hor_le _).trans (by trop [w.shift.1]), w.shift.2.trans (by tfast)⟩
  have reg : RegularOn f (port i).U := ((tape_reg (i := i)).freeze t).mono (fun _ h => ⟨ht, h⟩)
  have open_site : IsOpen (port i).U := (StationLaw.openU _).isOpen
  have d : Disc (fun z => f (s.atZ z)) := (BDisc.of_cjet_line open_site reg jet v
    (fun _ hz => w.through (unit_mem hz))).disc
  have det z (hz : ‖z‖ < 1) : (f (s.atZ z)).1.det = 1 :=
    (launched (w.through (unit_mem hz))).steady.det _ ht
  exact ⟨d.fst, d.snd.matMul (d.fst.matInv_of_norm_le
    (fun z hz => by rw [det z hz, det 0 (by simp)]))⟩

/-! ### Temporal widths -/

/-- Catch low and late used at every time throughout the requested width. -/
lemma lamp (hx : x ∈ (port i).U) {r m : ℝ}
    (pos : 0 < r) (pm : 0 < m) (low : m * r < 1)
    (d : ∀ s : 𝓡, ‖s - t‖ ≤ r → s ∈ road ∧ ∃ w : ℝ, r ≤ w ∧
      Geo.Catch shortPose (MovingDomain.fibre (full t2.m) s) s w m) :
    Lamp (ray i x) t r := by
  let W := Metric.ball t r
  let B := {v : 𝓡 | ‖v‖ ≤ r}
  have on (s) (h : s ∈ W) : ‖s - t‖ ≤ r := by
    rw [← dist_eq_norm]; exact (Metric.mem_ball.mp h).le
  have stay : W ⊆ road := fun s h => (d s (on s h)).1
  have j (s) (hs : ‖s - t‖ ≤ r) :
      JetBound B (ray i x).F s sketch ∧ JetBound B (ray i x).A s m := by
    obtain ⟨hs', w, l, g⟩ := d s hs
    have xw : (s, x) ∈ full t2.m := ⟨hs', (Station.red (s := station i) hx).1⟩
    have sub : B ⊆ {v : 𝓡 | ‖v‖ ≤ w} := fun _ h => le_trans h l
    have fr := Geo.Catch.frame (q := (s, x)) g xw ((launched hx).steady.det s hs')
    exact ⟨(fr.mono_set sub).mono (Premium.short.glass.size _ xw).coarse,
      (g.grad _ xw).mono_set sub⟩
  have lines : DiscRegion 𝓡 W B := discRegion_ball pos le_rfl
  have ht := Metric.mem_ball_self (x := t) pos
  have reg : RegularOn (ray i x).A W :=
    (strain_reg (i := i)).comp (RegularOn.id.prod (.const x)) (fun _ h => ⟨stay h, hx⟩)
  exact {
    grad := ⟨m, pm, low, fun s hs => ⟨(d s hs).1, (j s hs).2.norm⟩⟩
    F := fun _ hv => (DiscMap.of_cjet lines ((launched hx).steady.reg.mono stay)
      (fun s h => (j s (on s h)).1) ht hv).disc
    A := fun _ hv => (DiscMap.of_cjet lines reg
      (fun s h => (j s (on s h)).2) ht hv).disc
  }

lemma low_site (hx : x ∈ (port i).U)
    (ht : t ∈ Icc (launch + PressureLaw.margin) (hand 12)) :
    Lamp (ray i x) t (slow 207.98)⁻¹ := by
  have h : t ∈ road :=
    route ⟨(le_add_of_nonneg_right margin_pos.le).trans ht.1, ht.2.trans off⟩
  have a : Atlas.deep t2.m t :=
    le_trans (by tfast) ((high_floor ht.2).trans (dipped_le _ _))

  have room : (slow 207.98)⁻¹ ≤ (slow 208)⁻¹ := by tfast
  apply lamp hx (m := slow 208.6) (by tfast) (by tfast) (by tfast)
  intro s hs
  have b := deep_tick le_rfl h.1 a (hs.trans room)
  have k := b.screen le_rfl h
  exact ⟨k, _, room, Premium.short.dawn.low s k (le_trans a (b.depth_eq le_rfl).ge)⟩

lemma late_site (hx : x ∈ (port i).U)
    (ht : t ∈ Icc (hand (-12)) (finish - PressureLaw.gap 680.97)) :
    Lamp (ray i x) t (cost 698)⁻¹ := by
  have h : t ∈ road :=
    route (wide_tape ⟨ht.1, ht.2.trans (sub_le_self _ (cpowN_pos _).le)⟩)
  have room : (cost 698)⁻¹ ≤ breadth t := by
    have l : ‖PressureLaw.gap 680.97‖ ≤ ‖finish - t‖ :=
      norm_mono (cpowN_pos _).le (le_sub_comm.mp ht.2)
    rw [norm_sub_rev] at l
    trop [l.trans (Ports.norm_sub_le_reach t)]
  apply lamp hx (m := big 356) (by tfast) (by tfast) (by tfast)
  intro s hs
  have b := breadth_tick h.1 (hs.trans room)
  have k := b.screen le_rfl h
  exact ⟨k, _, room.trans_eq b.breadth_eq.symm, Premium.short.dawn.through s k⟩

lemma ready (i) : (port i).Ready where
  width _ h _ v := Station.step h (by trop [v.1]) (by trop [v.2])
  frames := film_reg
  strain := strain_reg
  ray _ := launched
  F _ h _ w := (paint_site h w).1
  A _ h _ w := (paint_site h w).2
  low _ h _ := low_site h
  late _ h _ := late_site h

end

/-! ## Construction steps -/

open Sharp Loom Cadence
open LocalProgram KernelSynthesis Analysis.AsymptoticField

section
variable [Scale] [Params] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Act] [Encore]
variable [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]
  [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]

/-- Retain the guarantee: given a filing, synthesis API and terminal,
can carry through and deliver releases (in particular scripts with
program guarantees). -/
class CanAsk [Canvas] : Prop where
  play [Switch] [Album] [Filed] [Kit] [KernelSynthesis.Theory] [Terminal] [Terminal.Law] :
    ∃ _ : Releases, Planned

variable [HarmonicTransfer.FarApart] [Trip]

open Album

abbrev canvas (j : Sharp.Port → Studio) : Canvas := ⟨fun i => (j i).chart⟩

lemma staged (j : Sharp.Port → Studio) (ready : ∀ i, (j i).Ready)
    (maps : ∀ i, (j i).Maps (scene i))
    (gate : Trip.gate = t1.gate nodeB) :
    letI := canvas j; CanAsk := by
  let := canvas j
  constructor
  intros
  let wish i := (j i).wish (focus i)
  -- Grid appointments based on the wishes.
  choose g issue using fun i =>
    Theory.issue (Filed.patch i) (Filed.timing i) ((ready i).target (Filed.timing i))
  -- Lens data and reading quality on this grid.
  have b (i) : (j i).Board (g i) := (ready i).board (issue i).1
  -- Invoke Roll synthesis.
  choose book h using fun i =>
    (issue i).2 (ready i).motion _ ((b i).ok Theory.toot) _ (Filed.source i)
  let : Releases := ⟨wish, g, fun i => (j i).panels (g i), book⟩
  refine ⟨inferInstance, {
    issued i := (issue i).1
    ticket i k := (maps i).ticket ((b i).row k)
    slope _ _ _ _ := rfl
    time _ _ _ _ := rfl
    ni i := (b i).raw_ni
    wide i k := ((b i).row k).wide
    ok i := (h i).1
    programs i := ?_ }⟩
  have e : Releases.oracle i = (j i).oracle (g i) := by
    unfold Releases.oracle
    rw [← gate]
    rfl
  rw [e]
  exact (h i).2

end

theorem short :
    WStep (HarmonicTransfer.FarApart GridOK Calendar Routes
      HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂ Atlas.DipOrder
      Atlas.ScreenOK Atlas.Premium Lights FinalInsertion.StationLaw FinalInsertion.Collars)
      (Audience Canvas Framed : CanAsk) := by
  filter_upwards
  intros
  let := itinerary
  let := canvas port
  have view : Audience := ⟨fun i => (maps i).access (ready i)⟩
  refine ⟨view, canvas port, ?_, staged _ ready maps rfl⟩
  constructor
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun _ => rfl
  · intro i x _ t _
    rw [(maps i).short]
    rfl
  · intro _ _ _ _ _
    rw [Atlas.ScreenOK.short]
    rfl

theorem ask : WStep (CanAsk Filed KernelSynthesis.Theory Terminal.Law) (Releases : Planned) := by
  filter_upwards
  intros
  exact CanAsk.play

end PressureFeedback.ShearAmplifier.Glass

end

end OAI.MathematicalPhysics.NavierStokes
