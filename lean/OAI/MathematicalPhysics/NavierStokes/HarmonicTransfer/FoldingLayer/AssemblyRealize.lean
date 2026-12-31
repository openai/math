module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Tale
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.MeanderProof
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.WaveProof
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Core
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Step
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.FoldingDynamics
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.SharpTransportThroughFoldingSteps
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.PrimRestore
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Exit
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.LabelRotationAndNodeGeometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.ReelTheory
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Signature OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.FoldingLayer

open Analysis.AsymptoticField ThroughLayer JoinedLayer
open scoped FastPack FastCol FastVJet FastControl

/-! ## Intermediate interfaces -/

@[expose] public section

wvariable MovingLoop.Base MovingLoop.Session Tip.TurnPlan Cmd Carriage

/-- A folding plan at the chosen exponents. We commit to the nominal
geometry, shuttle and command before seeing any layer data. -/
structure Plan where
  r : Route
  w : Puppet r
  route : r.Good
  starts : r.Starts clogN⁻¹ (MovingLoop.Base.atlas.place ∘ MovingLoop.Base.atlas.pillow.proj)
  expansion : ‖r.q r.N‖ = de 1
  layout : r.LaidOut Tip.TurnPlan.turn
  puppet : w.Good
  vel : velocity = w.vel
  map : Carriage.map = w.cart

class Planned : Prop where
  possible : Nonempty Plan

/-- Ready to cross the cut, given inner solves. -/
class CanPass [Capacity] [Tale] : Prop where
  exit [Router] [RouterLaw] [Inner] [InnerLaw] [Boxes] :
    ∃ _ : Tip.FeedPlan, ∃ _ : Tip.FeedOK, ∃ _ : Passenger, ∃ _ : PassengerLaw, TipSeam

end

/-! ## Fix the folding plan

We can prepare folding, given atlas and session, even if chosen
after the exponents:
for an inverse-log clearance gap fix a natural-number budget for endpoint
cost, then separate exponents enough to cover that budget and to
have a suitably tame synthesis.
-/

public theorem plan [Sig.SymTheory] [HarmCol] [HarmColShift] [HarmColAlgebra] :
    WStep (MovingLoop.Base MovingLoop.Session)
      (Tip.TurnPlan Tip.TurnOK Cmd CmdLaw Carriage CarriageLaw : Planned) := by
  obtain ⟨K, route⟩ := Meander.exists_route
  have e : Earlier 1 (fun _ => (K : ℝ)) := fun _ _ _ => rfl
  filter_upwards [e.eventually_lt_B, eventually_wave] with p hk hw
  intros
  have ha := MovingLoop.Base.good
  have hD : 1 < de 1 := Real.one_lt_exp_iff.mpr (mul_pos (p.B_pos _) zero_lt_one)
  obtain ⟨r, t, hr, h₀, hq, ht, hc⟩ := route _ ha _ hD
  obtain ⟨w, h⟩ := hw r hr hq K hc hk.le
  let turn : Tip.TurnPlan := ⟨t⟩
  let cmd : Cmd := ⟨w.pulse⟩
  let ride : Carriage := ⟨w.cart⟩
  exact ⟨turn, ⟨ht.good⟩, cmd, ⟨h.active⟩, ride, ⟨h.portage, h.arrive⟩,
    ⟨⟨r, w, hr, h₀, hq, ht, h, rfl, rfl⟩⟩⟩

/-! ## Solving the folding dynamics on trials

From the entering family on the charging band, obtain a starting sample
and run the solver. Result still in local step times; each step has
to be realized on the corresponding (reversed) segment in stage time.
-/

section

wvariable MovingLoop.Base MovingLoop.Session Tip.TurnPlan Cmd Carriage ChamberSolution.Annals

/-- Data on the step schedule. Stress strength equals trial stress (`σ` here).
`d.error` controls shifts and is independent of trial and stress. -/
structure Record extends Plan where
  tube : Tube r (ps 1)
  tubeGood : tube.Good
  error : ℝ
  small : error < 1
  first : Prompt → 𝓡 → Sample
  story : Prompt → 𝓡 → Story
  good {p : Prompt} (hp : p.OK) {σ} (hs : ‖σ‖ ≤ Slot.sigLoose) :
    (story p σ).Good tube error w.act w.clock ⟨first p σ, σ⟩
  plot {p : 𝓡 → Prompt} {σ : 𝓡 → 𝓡} (ep : Disc p) (es : Disc σ)
    (ok : ∀ z, ‖z‖ < 1 → (p z).OK ∧ ‖σ z‖ ≤ Slot.sigLoose) :
    Story.Plot (fun z => story (p z) (σ z)) r w.act
  seam {p : Prompt} (hp : p.OK) {σ} (hs : ‖σ‖ < Slot.tiny) :
    ((story p σ).piece 0).raw 0 = ChamberSolution.Annals.layer p (ChargingGeometry.entry, σ)

wvariable FarApart Planned MovingLoop.Room MovingLoop.Threaded Entry.BandLaw

open Entry

theorem exists_record [Sig.SolveTheory] [Sig.FlowTheory] [NearlyInternal.ColKernelTheory] :
    Nonempty Record := by
  obtain ⟨plan⟩ := Planned.possible
  obtain ⟨slope, error, take, dec⟩ :=
    decant plan.route plan.starts BandLaw.good
  obtain ⟨tube, ht, slope_eq⟩ := plan.route.exists_tube dec.frame
  obtain ⟨run, hr⟩ := dynamics ht dec.min dec.small plan.puppet.drive

  let start (p : Prompt) (σ : 𝓡) : Start := ⟨take (swatch (p.request σ)), σ⟩
  have ok {p : Prompt} (hp : p.OK) {σ} (hs : ‖σ‖ ≤ Slot.sigLoose) :
      (start p σ).Valid tube error := by
    have h := BandLaw.ok (hp.request hs)
    exact ⟨slope_eq.symm ▸ dec.profile h, dec.full h, dec.mass_le h, hs⟩
  refine ⟨plan, tube, ht, error, dec.small, fun p σ => (start p σ).sample,
    fun p σ => run (start p σ), fun hp _ hs => hr.good (ok hp hs), ?_, ?_⟩
  · intro p σ ep es h
    have request z hz := (h z hz).1.request (h z hz).2
    have e : Disc (fun z => (p z).request (σ z)) := ep.fst.fst.prodMk (ep.fst.snd.prodMk es)
    exact hr.plot (fun z hz => ok (h z hz).1 (h z hz).2)
      ⟨dec.plot (fun z hz => BandLaw.ok (request z hz)) (BandLaw.plot e request), es⟩
  · intro p hp σ hs
    have h : ‖σ‖ ≤ Slot.sigLoose := hs.le.trans (by tfast)
    exact (hr.good (ok hp h)).enter.unique (dec.rep (BandLaw.ok (hp.request h))
      (BandLaw.represents hp (show ‖σ‖ < Slot.sigWorking from hs.trans (by tfast))))

end

/-! ## Making the physical layer -/

section

open HyperfiniteJoining Set Metric

/-! ### Solutions and tags on individual pieces -/

variable [Scale] [par : Params]

theorem Gesture.Good.far_of_large {w : Gesture} {r i} (hw : w.Good r i)
    {t} (ht : t ∈ times) {x} (hx : 1 < ‖x‖) : w.Far r i t x := by
  intro y _
  exact hx.le.trans (um_sub_eq_right ((hw.jet ht y).norm.trans_lt hx)).ge

namespace Piece.Good

variable {q : Piece} {r w i μ τ} (h : q.Good r w i μ τ)
include h

theorem scene [FarApart] (hw : w.Good r i) :
    Scene times w.cmd (fun _ => μ) (fun _ => τ) coarse waveWidth q.raw where
  isOpen := Dyn.times_open
  large := by tfast
  reg := h.picture.reg
  confined := h.confined
  jet _ ht := h.jet ht
  safe _ ht := (h.picture.window _ ht).safe
  div _ ht := (h.picture.window _ ht).div
  shader := h.picture.eqn
  far _ ht x hx := ((h.far ht (hw.far_of_large ht hx)).left
    (fun _ h => ⟨h, mem_closedBall_self zero_le_one⟩)).mono (show quiet ≤ coarse by tfast)

theorem ribbon [FarApart] :
    Ribbon times (fun t => (q.raw t).vel (w.cmd t) μ) coarse q.tag where
  isOpen := Dyn.times_open
  large := by tfast
  reg := h.tag_reg
  confined _ ht := h.tag_support ht
  jet _ ht x := (h.tag_jet ht x).mono (by tfast)
  transported _ ht := h.advects ht

end Piece.Good

/-! ### Retiming and scheduling -/

namespace Tempo

variable {r : Route} (c : Tempo r) {t : 𝓡}

/-- Place a family of fold pieces on the timeline. -/
def play {Y : Type} (f : 𝓡 → 𝓡 → Y) (i : Hyper ℕ) :=
  f (c.leg i) ∘ c.u i

/-- Step index at a given instant. -/
def turn (t : 𝓡) := c.leg (c.line.idx t)

/-- Local time. -/
def localTime (t : 𝓡) := c.u (c.line.idx t) t

theorem hours_eq : hours = HyperfiniteJoining.stage c.line.start c.line.stop := by
  rw [c.start, c.stop]; rfl

theorem stage_idx (ht : t ∈ hours) : t ∈ c.stage (c.line.idx t) :=
  c.line.thicken_idx (by rw [c.hours_eq] at ht; exact ht)

theorem turn_mem (t) : c.turn t ∈ r.steps :=
  c.leg_mem (c.line.idx_lt _)

theorem time_mem (ht : t ∈ hours) : c.localTime t ∈ times :=
  c.u_mem (c.line.idx_lt _) (c.stage_idx ht)

section

variable {Y : Type} {f : 𝓡 → 𝓡 → Y}
  (eq : ∀ {j}, j ∈ r.steps → j + 1 ∈ r.steps → f j 1 = f (j + 1) 0)
include eq

theorem seam (i) (hi : i + 1 < c.line.n) :
    c.play f i (c.line.t (i + 1)) = c.play f (i + 1) (c.line.t (i + 1)) := by
  have h : i < c.line.n := (Hyper.lt_hsucc i).trans hi
  simp only [play, Function.comp_apply, c.u_right, c.u_left hi]
  rw [eq (c.leg_mem hi), c.leg_succ hi]
  rw [c.leg_succ hi]; exact c.leg_mem h

theorem at_start : c.line.glue (c.play f) c.line.start = f (r.N - 1) 1 := by
  unfold Timeline.start
  rw [c.line.glue_eq (c.seam eq) c.line.pos (c.line.left_mem c.line.pos),
      play, Function.comp_apply, c.leg_zero, c.u_left c.line.pos]

theorem at_stop : c.line.glue (c.play f) c.line.stop = f 0 0 := by
  have h := c.line.last_lt
  have e := c.line.last_add
  rw [Timeline.stop, ← e, c.line.glue_eq (c.seam eq) h (c.line.right_mem h),
      play, Function.comp_apply, Timeline.last, c.leg_last, c.u_right]

end

theorem ni {Y : Type} {Y₀} [Model Y Y₀] {f : 𝓡 → 𝓡 → AsymptoticVector3 → Y}
    (h : NearlyInternalOn (fun q => f q.1 q.2.1 q.2.2) (r.steps ×ˢ times ×ˢ univ)) :
    NearlyInternalOn (fun q : Hyper ℕ × 𝓡 × AsymptoticVector3 => c.play f q.1 q.2.1 q.2.2)
      {q | q.1 < c.line.n ∧ q.2.1 ∈ c.stage q.1} := by
  refine h.comp (f := fun q : Hyper ℕ × 𝓡 ×
    AsymptoticVector3 => (c.leg q.1, c.u q.1 q.2.1, q.2.2)) ?_ ?_
  · refine (c.leg_ni.comp NearlyInternalOn.id.fst fun _ hx => hx.1).prod
      (NearlyInternalOn.prod ?_ NearlyInternalOn.id.snd.snd)
    exact c.ni_u.comp
      (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst) fun _ hx => ⟨hx.1, trivial⟩
  · exact fun _ hx => ⟨c.leg_mem hx.1, c.u_mem hx.1 hx.2, trivial⟩

end Tempo

namespace Puppet.Performs

variable {r : Route} {P : Puppet r} (p : P.Performs)
include p

theorem command [HarmCol] {I} : HyperfiniteJoining.Command I P.vel :=
  .ceval p.active.reg

variable [FarApart] {i} (hi : i < P.line.n) {q : Piece} {τ}
  (hq : q.Good r (P.act (P.leg i)) (P.leg i) P.clock τ)
include hi hq

theorem scene :
    Scene (P.stage i) P.vel (fun _ => 1) (fun _ => τ) budget sight (q.raw ∘ P.u i) := by
  have w := p.drive.wave (P.leg_mem hi)
  refine ((hq.scene w).affine isOpen_stage
    (P.u_mem hi) (P.affine i) ?_ ?_).congr ?_ (fun _ _ => inv_mul_cancel₀ P.clock_neg.ne)
      (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [norm_inv, P.clock_norm]; tfast
  · rw [norm_inv, P.clock_norm]; tfast
  · intro t ht
    dsimp only
    rw [p.match_act hi ht, inv_smul_smul₀ P.clock_neg.ne]

theorem ribbon {f : 𝓡 → Raw} (hf : EqOn f (q.raw ∘ P.u i) (P.stage i)) :
    Ribbon (P.stage i) (fun t => (f t).vel (P.vel t) 1) gear (q.tag ∘ P.u i) := by
  refine (hq.ribbon.affine isOpen_stage (P.u_mem hi) (P.affine i) ?_).congr ?_ (fun _ _ => rfl)
  · rw [norm_inv, P.clock_norm]; tfast
  · intro t ht
    funext x
    simp only [Pi.smul_apply, Raw.vel, p.match_act hi ht, smul_add,
      inv_smul_smul₀ P.clock_neg.ne, hf ht, Function.comp_apply, one_smul]

end Puppet.Performs

/-! ### The physical layer -/

namespace Record

wvariable MovingLoop.Base MovingLoop.Session Tip.TurnPlan Cmd Carriage ChamberSolution.Annals

def scenes (d : Record) (p : Prompt) (σ : 𝓡) :=
  d.w.play fun j => ((d.story p σ).piece j).raw

def layer (d : Record) (p : Prompt) : Vortex :=
  fun z => d.w.line.glue (d.scenes p z.2) z.1

def tags (d : Record) (p : Prompt) :=
  d.w.play fun j => ((d.story p 0).piece j).tag

def tag (d : Record) (p : Prompt) :=
  d.w.line.glue (d.tags p)

abbrev tale (d : Record) : Tale := ⟨d.layer⟩

variable (d : Record)

section
variable {p : Prompt} (hp : p.OK)
include hp

theorem start {σ} (hs : ‖σ‖ ≤ Slot.sigLoose) :
    d.layer p (Slot.flip, σ) = ((d.story p σ).piece (d.r.N - 1)).raw 1 := by
  rw [← d.w.start]
  exact d.w.at_start (d.good hp hs).seam

theorem stop {σ} (hs : ‖σ‖ ≤ Slot.sigLoose) :
    d.layer p (d.w.line.stop, σ) = ((d.story p σ).piece 0).raw 0 :=
  d.w.at_stop (d.good hp hs).seam

/-! ### Admissibility of tags and smallness of induced velocity -/

theorem mark :
    Marked (d.layer p (d.w.line.stop, 0)) (d.tag p d.w.line.stop) := by
  have hs : ‖(0 : 𝓡)‖ ≤ Slot.sigLoose := by rw [norm_zero]; exact (Real.exp_pos _).le
  have g := d.good hp hs
  let f := ((d.story p 0).piece 0).tag 0
  have eq : d.tag p d.w.line.stop = fun x => ((f x).1, (f x).1 • x) :=
    (d.w.at_stop g.seam_tag).trans (funext fun x => Prod.ext rfl (g.enter_tag x))
  rw [d.stop hp hs, eq]
  have hi := d.route.zero_step
  apply Ribbon.marked_label (A := fun x => (f x).1)
  · exact ((g.piece hi).tag_reg.comp ((RegularOn.const 0).prod RegularOn.id)
      fun _ _ => ⟨show 0 ∈ times by simp [times], trivial⟩).fst
  · intro x hx
    apply g.marker
    intro he
    exact hx (congrArg Prod.fst he)

variable [FarApart]

theorem mild : Mild d.w.line (d.layer p).base (TwoRegionControl.e 200) 1 where
  nonneg := zero_le_one
  small _ hi := by rw [d.w.duration hi, norm_neg, d.w.clock_norm]; tfast
  velocity t ht x _ := by
    rw [← d.w.hours_eq] at ht
    exact ((d.good hp (σ := 0) (by tfast)).piece (d.w.turn_mem t)).calm
      (d.w.time_mem ht) x
  vacuum := by
    refine ⟨1, zero_lt_one, ?_⟩
    intro t ht x _ hx
    rw [← d.w.hours_eq] at ht
    exact ((d.good hp (σ := 0) (by tfast)).piece (d.w.turn_mem t)).calm_deriv
      (d.w.time_mem ht) hx

/-! ### Gluing on a hyperfinite timeline; reel by stress contraction -/

variable [NearlyInternal.ColKernelTheory] [HarmCol]

theorem scene {σ} (hs : ‖σ‖ ≤ Slot.sigLoose) :
    Scene hours d.w.vel (fun _ => 1) (fun _ => σ) budget sight (fun t => d.layer p (t, σ)) ∧
      ∀ i, i < d.w.line.n →
        EqOn (fun t => d.layer p (t, σ)) (d.scenes p σ i) (d.w.stage i) := by
  rw [d.w.hours_eq]
  have g := d.good hp hs
  have a := d.puppet
  exact Scene.glue (f := d.scenes p σ) d.w.fits (fun _ hi => a.scene hi (g.piece (d.w.leg_mem hi)))
    (by tfast) a.command.reg (.const _) (.const _) (d.w.ni g.ni) (d.w.seam g.seam)

theorem ribbon :
    Ribbon hours (fun t => ((d.layer p).base t).vel (d.w.vel t) 1) gear (d.tag p) := by
  have hs : ‖(0 : 𝓡)‖ ≤ Slot.sigLoose := by tfast
  have a := d.puppet
  have g := d.good hp hs
  obtain ⟨s, e⟩ := d.scene hp hs
  rw [d.w.hours_eq] at s ⊢
  exact (Ribbon.glue (q := d.tags p) d.w.fits
    (fun i hi => a.ribbon hi (g.piece (d.w.leg_mem hi)) (e i hi))
    (s.reg_vel a.command.reg (.const _)) (d.w.ni g.ni_tag) (d.w.seam g.seam_tag)).1

theorem reel : Reel hours d.w.vel (fun _ => 1) budget (d.layer p) where
  large := by tfast
  command := d.puppet.command
  scene σ hs := by simpa using (d.scene hp (hs.le.trans (by tfast))).1
  disc t ht x a ha := by
    -- Raw disc control on a contracted disc in a larger family.
    let δ := cpowN (-par.B 251)
    have plot := d.plot (.const p) ((Disc.const (a / δ)).mul Disc.id) fun z hz => ⟨hp, by
      dsimp [δ]
      rw [norm_mul, norm_div, norm_cpowN]
      exact ((mul_le_of_le_one_right (by positivity) hz.le).trans
        (div_le_div_of_nonneg_right ha.le (Real.exp_pos _).le)).trans (by tfast)⟩
    refine ((plot.piece (d.w.turn_mem t)).raw (d.w.time_mem ht)
      x (δ := δ) (by unfold δ; tfast)).congr ?_
    intro z _
    rw [← mul_assoc, div_mul_cancel₀ a (cpowN_pos _).ne']
    rfl

end

/-! ### Far field and vacuum -/

/-- Vacuum points, including large exterior points and also points
in the shuttle pocket. -/
def Clear (d : Record) (t : 𝓡) (x : AsymptoticVector3) :=
  (d.w.act (d.w.turn t)).Far d.r (d.w.turn t) (d.w.localTime t) x

section
variable {t : 𝓡} {x : AsymptoticVector3} (ht : t ∈ hours)
include ht

theorem clear_large (hx : 1 < ‖x‖) : d.Clear t x :=
  (d.puppet.drive.wave (d.w.turn_mem t)).far_of_large (d.w.time_mem ht) hx

theorem vacuum {p : Prompt} (hp : p.OK) {σ} (hs : ‖σ‖ ≤ Slot.sigLoose)
    (hx : d.Clear t x) : d.layer p (t, σ) x = 0 :=
  ((d.good hp hs).piece (d.w.turn_mem t)).vacuum (d.w.time_mem ht) hx

theorem disc {p : 𝓡 → Prompt} (hp : Disc p) (ok : ∀ z, ‖z‖ < 1 → (p z).OK)
    {σ} (hs : ‖σ‖ ≤ Slot.sigLoose) (hx : d.Clear t x) :
    Disc (fun z => (d.layer (p z)).b (t, σ) x) :=
  ((d.plot hp (.const σ) fun z hz => ⟨ok z hz, hs⟩).piece (d.w.turn_mem t)).far
    (d.w.time_mem ht) hx

theorem jet [FarApart] {p : Prompt} (hp : p.OK) {σ} (hs : ‖σ‖ ≤ Slot.sigLoose)
    (hx : d.Clear t x) :
    JetBound (closedBall 0 1) ((d.layer p).b (t, σ)) x (scalePowerNorm (-0.84)) :=
  ((((d.good hp hs).piece (d.w.turn_mem t)).far (d.w.time_mem ht) hx).right
    (fun _ h => ⟨mem_closedBall_self (Real.exp_pos _).le, h⟩)).mono (by tfast)

end

/-! ### Combining with command geometry; extracting the results -/

theorem clear_pocket {t} (ht : t ∈ hours) {x} (hx : x ∈ pocket t) : d.Clear t x := by
  obtain ⟨y, hy, hx⟩ := hx
  rw [d.map] at hx
  exact d.puppet.far (d.w.line.idx_lt _) (d.w.stage_idx ht) hy hx

variable [FarApart]

theorem archiveSeam : letI := d.tale; ArchiveSeam := by
  let tale := d.tale
  constructor
  intro p hp σ hs
  exact (show d.layer p (ChargingGeometry.entry, σ) = _ by
    rw [← d.w.stop, d.stop hp (hs.le.trans (by tfast))]).trans (d.seam hp hs)

variable [HarmCol] [NearlyInternal.ColKernelTheory]

theorem stable {p : Prompt} (hp : p.OK) :
    Route.Stable d.w.line d.w.vel d.w.q ‖TwoRegionControl.rSide‖
      (TwoRegionControl.e 200) 1
      (d.layer p).base (d.tag p) :=
  d.puppet.route.stable (d.mild hp) d.puppet.command
    (d.w.hours_eq ▸ (d.scene hp (by tfast)).1)
    (d.w.hours_eq ▸ d.ribbon hp) (d.mark hp)

theorem split : letI := d.tale; Split := by
  let tale := d.tale
  constructor
  intro p hp y
  rw [d.vel, ← d.w.start, ← d.w.stop]
  intro hy hx
  have lt := d.w.line.last_lt
  have succ := d.w.line.last_add
  obtain ⟨small, dist⟩ := (d.stable hp).endgame _ succ y hy (hx.trans (by tfast))
  rw [d.w.duration lt, norm_neg, d.w.clock_norm] at dist
  exact d.puppet.cone ((le_max_right ..).trans (small.trans_le (max_le (by tfast) hx)))
    (dist.trans_lt (by tfast))

theorem ambient {p : Prompt} (hp : p.OK) :
    Ambient hours velocity (fun _ => 1) budget
      (scalePowerNorm (-0.84)) ‖TwoRegionControl.rSide‖ (d.layer p) := by
  have hr : Room ((d.layer p).current d.w.vel) d.w.vel
    hours workspace ‖TwoRegionControl.rSide‖ budget := by
    rw [d.w.hours_eq]
    exact (d.stable hp).room
  rw [d.vel]
  refine (d.reel hp).ambient le_rfl ?_ ?_ hr fun _ ht _ hx =>
    (d.jet ht hp (by tfast) (d.clear_large ht hx)).norm
  · exact sub_lt_self _ (cpowN_pos _)
  · rw [Slot.flip, sub_sub_cancel]; tfast

theorem taleLaw : letI := d.tale; TaleLaw := by
  let tale := d.tale
  refine ⟨fun _ hp => d.ambient hp, ?_⟩
  intro p hp ok
  refine Reel.glow (fun z hz => ⟨_, _, (d.ambient (ok z hz)).toHarvest⟩) ?_
  intro ⟨t, σ⟩ j x hx
  obtain ⟨ht, hs⟩ := mem_scope.mp j
  exact d.disc ht hp ok (hs.le.trans (by tfast)) (d.clear_large ht hx)

theorem pocketLaw : letI := d.tale; PocketLaw := by
  let tale := d.tale
  constructor
  · intro p hp t ht x hx σ hs
    have k := Icc_subset_stage ht
    exact d.vacuum k hp (hs.le.trans (by tfast)) (d.clear_pocket k hx)
  · intro p hp t ht x hx
    have k := Icc_subset_stage ht
    have clear := d.clear_pocket k hx
    exact ⟨d.jet k hp (by tfast) clear, ((d.reel hp).variation_spatial k
      (fun _ hs => d.jet k hp (hs.le.trans (by tfast)) clear)).mono (by tfast)⟩
  · intro p hp ok t ht x hx
    have k := Icc_subset_stage ht
    have clear := d.clear_pocket k hx
    exact ⟨d.disc k hp ok (by tfast) clear,
      Reel.variation_disc (L := d.layer ∘ p)
        (fun z hz => ⟨_, _, (d.ambient (ok z hz)).toHarvest⟩) k
        (fun _ hs => d.disc k hp ok (hs.le.trans (by tfast)) clear)⟩

end Record
end


namespace Record

wvariable MovingLoop.Base MovingLoop.Session Tip.TurnPlan Cmd Carriage ChamberSolution.Annals

variable (d : Record)

/-- Registered sample at flip. -/
abbrev sample (p : Prompt) (σ : 𝓡) := (d.story p σ).last

theorem shift {p : Prompt} (hp : p.OK) {σ} (hs : ‖σ‖ ≤ Slot.sigLoose) (x) :
    ‖(d.sample p σ).eta x‖ ≤ (de 1)⁻¹ := by
  obtain ⟨g, hg, eq⟩ := (d.good hp hs).last
  rw [sample, eq, ← d.expansion]
  exact ((hg.profile d.route.N_node).eta.co x).le.trans
    (mul_le_of_le_one_left (by positivity) d.small.le)

theorem rate : ‖d.r.rate (ps 1) d.r.N‖ = de 1 * pe 1 := by
  rw [(d.route.node d.route.N_node).norm_rate, d.expansion, ps, norm_cpowN]

wvariable FarApart

section
wvariable RouterLaw InnerLaw Boxes

private theorem close_zero {u} (hu : u ∈ smallerBox) {σ} (hs : ‖σ‖ ≤ passengerRadius) (x) :
    ‖(d.sample (Inner.prompt u) σ).eta x - (d.sample (Inner.prompt 0) 0).eta x‖ ≤
      ‖d.r.rate (ps 1) d.r.N‖⁻¹ := by
  obtain ⟨v, hv, rfl⟩ := hu
  let τ := σ / trimDown
  have hu (z : 𝓡) (hz : ‖z‖ < 1) := Boxes.control.smul hz.le hv
  have hp := Inner.prompt_rig (by simpa only [zero_add] using Disc.line 0 v) hu
  have hσ (z : 𝓡) (hz : ‖z‖ < 1) : ‖z • τ‖ ≤ Slot.sigLoose := by
    rw [norm_smul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans
    dsimp only [τ]
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hs (norm_nonneg _)).trans (by tfast)
  have hpok z hz := Inner.prompt_ok (hu z hz)
  have plot := d.plot hp (Disc.id.smul (Disc.const τ)) (fun z hz => ⟨hpok z hz, hσ z hz⟩)
  have gain := (plot.last.eta x).norm_sub_zero_le (fun z hz => d.shift (hpok z hz) (hσ z hz) x)
    Boxes.strict
  have eq : trimDown • τ = σ := mul_div_cancel₀ _ (by tfast)
  simp only [eq, zero_smul] at gain
  rw [d.rate]
  exact gain.trans (by tfast)

end

private theorem canPass : letI := d.tale; CanPass := by
  let tale := d.tale
  constructor
  intros
  have ok {u} (hu : u ∈ smallerBox) := Inner.prompt_ok (Boxes.sub hu)
  have loosens : passengerRadius ≤ Slot.sigLoose := by tfast
  have last {u} (hu : u ∈ smallerBox) {σ} (hs : ‖σ‖ ≤ passengerRadius) :=
    d.good (ok hu) (hs.trans loosens)

  have R := d.tubeGood.restores d.small
  have center := (last Boxes.small.zero (by tfast : ‖(0 : 𝓡)‖ ≤ passengerRadius)).last
  have hq : 1 < ‖d.r.q d.r.N‖ := by rw [d.expansion]; tfast
  obtain ⟨F, readout, hF, P⟩ := d.route.pass d.layout d.expansion
    (R.frame center) d.rate (R.small hq center)
  have good {u} (hu : u ∈ smallerBox) {σ} (hs : ‖σ‖ ≤ passengerRadius) :=
    R.terminal (last hu hs).last center (d.close_zero hu hs)

  let feed : Tip.FeedPlan := ⟨F⟩
  let passenger : Passenger := ⟨fun u σ => ⟨readout (d.sample (Inner.prompt u) σ).restore, σ⟩⟩
  refine ⟨feed, ⟨hF⟩, passenger, ⟨?_, fun _ _ _ _ => rfl, ?_⟩, ⟨?_⟩⟩
  · intro u hu σ hs
    exact P.valid (good hu hs) (fun _ => (last hu hs).full _) (hs.trans (by tfast))
  · intro u σ eu hu es hs
    refine ⟨P.plot (fun z hz => good (hu z hz) (hs z hz)) ?_, es⟩
    refine R.plot (fun z hz => (last (hu z hz) (hs z hz)).last) ?_ ?_
    · exact (d.plot (Inner.prompt_rig eu fun z hz => Boxes.sub (hu z hz)) es
        (fun z hz => ⟨ok (hu z hz), (hs z hz).trans loosens⟩)).last
    · intro z hz x
      exact um_trans' (d.close_zero (hu z hz) (hs z hz) x)
        (d.close_zero (hu 0 (by simp)) (hs 0 (by simp)) x)
  · intro u hu σ hs
    have hs' : ‖σ‖ ≤ passengerRadius := hs.le.trans (by tfast)
    have g := last hu hs'
    change d.layer _ _ = _
    rw [d.start (ok hu) (hs'.trans loosens)]
    exact (P.raw (good hu hs') (R.rep g.last g.leave)).symm

end Record

/-! ## Wiring -/

public theorem realize [HarmCol] [Sig.SolveTheory] [Sig.FlowTheory]
    [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Planned MovingLoop.Room MovingLoop.Threaded Entry.BandLaw)
      (Tale TaleLaw ArchiveSeam PocketLaw Split : CanPass) := by
  filter_upwards with p
  intros
  obtain ⟨d⟩ := exists_record
  let tale := d.tale
  exact ⟨tale, d.taleLaw, d.archiveSeam, d.pocketLaw, d.split, d.canPass⟩

public theorem exit : WStep (RouterLaw InnerLaw Boxes CanPass)
    (Tip.FeedPlan Tip.FeedOK Passenger PassengerLaw : TipSeam) := by
  filter_upwards with p
  intros
  exact CanPass.exit

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
