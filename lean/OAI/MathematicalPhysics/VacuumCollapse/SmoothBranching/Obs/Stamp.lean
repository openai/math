module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Worker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.ETracks
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Calib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Discrete
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Stride
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.PinLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.StationAPI

/-!
# Observable calibration

We assemble the chamber guarantees. In particular the same expansion
block spacing is used for
* angular statistics,
* positional comparison,
* frequency tracking,
* analysis of the calendar and of emission.

In E we get
* from `Closed.Passage`, the horizon dynamics, north-south depth, and
  finite-past property;
* from station calibration and comparison during the run,
  angular bunching and sink contraction, convergence of shifted metrics,
  and the sharp estimate near the pin;
* from block shadowing, positional control of long flights from an exit
  condition;
* from EGain, the sharp two-contribution formula for frequency;
* from Angular, the depth law.

The exit condition and use of these results in world geometry are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Stamp

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open Filter Set EGain EngineConfig Graph
open scoped Matrix.Norms.Elementwise Topology ContDiff

lemma shift (a : ℝ) (z : V 4) :
    tx (a + z 0) (sp z) = z + tx a 0 := by
  funext i
  cases i using Fin.cases <;> simp [add_comm]
  rfl

variable [BaseStation] [ECore] [SceneData] [Stride]

open SceneData Stride

section

variable [Era]

/-- Calendar, stride and rates for an entire run (both clocks,
all arrival observers and logs, both world constructions). -/
@[expose] public def dials : Dials where
  cal := Era.cal
  T := T
  chi := χ
  beta := beta T (fun x => SphereField.φ s.B (T, x)) sink
  iModel := BaseStation.i
  eModel := BaseStation.e
  graph := ECore.Γ.r
  src := src
  sink := sink
  slow := slow T (fun x => SphereField.φ s.B (T, x)) sink

@[expose, instance_reducible] public def control : Control := ⟨dials⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Obs.Stamp.control

end

variable [SceneRadius] [Bunched]

section

variable [Target] [SceneStride] [SpeedAPI] [SceneOK]

public lemma angular : Angular.Model χ T s.B src sink SceneRadius.radius where
  chi_pos := SceneOK.valid.toLocal.dynamics.chi_pos
  T_pos := SceneStride.ready.good.T_pos
  field := SceneStride.ready.good.field
  model := SceneStride.ready.good.model
  bunch := Bunched.prepared.bunch_sink

public theorem valid [Angular.Theory] [Era] [EngineConfig] [Era.Valid] [Calib]
    (small : (fw.κ : ℝ) < 0.01) :
    dials.Valid fw := by
  obtain ⟨slow, rates, beta⟩ := Angular.Theory.rates angular
  exact
    { timed := ⟨Era.Valid.period, Era.Valid.b, Era.Valid.slip, Era.runs⟩
      T_pos := angular.T_pos
      slow_pos := slow
      rates := rates
      beta_lt := beta
      chi_lt := Calib.lt.trans (by unfold Firmware.d; linarith only [small]) }

attribute [local instance] control

public theorem makeControlOK [Angular.Theory] [Era] [EngineConfig] [Era.Valid] [Calib]
    [EmitterStart] [Issue] [Emitter.Ready] :
    ControlOK := ⟨valid Emitter.Ready.κ_lt⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Obs.Stamp.makeControlOK

end

section

variable {ge g : Bichar.Met} {G : Horizon} {o : ℝ}

lemma intoBlock (tame : Tame ge g BaseStation.e T) : Block.Input model BaseStation.e ge T χ := by
  apply Bunched.prepared.input
  refine ⟨g, fun p _ => ⟨(tame.regular_g p).cd.of_le (by decide), ?_⟩, fun p _ => ?_⟩
  · obtain ⟨c, hc, e⟩ := tame.conformal p
    exact ⟨c⁻¹, inv_pos.mpr hc, by rw [e, inv_smul_smul₀ hc.ne']⟩
  · simp only [shift]
    exact (tame.tends p).of_le (by decide)

variable [Target] [SceneStride] [GoodStride] [SceneOK] [SpeedAPI]
variable [Lor.PathTheory] [BarrierAPI] [Block.API]
variable {k : ℕ} {lo : ℝ} {L : NNReal} {gate cap : RadGraph}

/-- Preparation for tracking light in E. -/
public theorem ready (hk : 2 ≤ k) (valid : G.Valid k o T lo L gate cap model ge)
    (tame : Tame ge g BaseStation.e T) :
    ∃ v depth, Ready ge g BaseStation.e G model o T χ v depth ∧
      Angular.Input χ T s.B src sink SceneRadius.radius o v depth G.star := by
  obtain ⟨v, depth, along, _, tends⟩ := valid.full
  have hk' : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have good : model.Good T := SceneStride.ready.good
  have cd : ContDiff ℝ 1 ge :=
    contDiff_iff_contDiffAt.mpr fun p => (tame.regular p).cd.of_le (by decide)
  exact ⟨v, depth, {
    tame := tame
    station := GoodStride.station _
    good := good
    pos := along.field.zero_mem
    basic := valid.basic.of_le hk'
    null := valid.null
    tends _ _ hx := (valid.tends _ hx).of_le hk'
    along := along
    shadow := shadow hk (intoBlock tame) good cd
      (fun p => (tame.regular p).sliced_near.self_of_nhds) valid },
    angular, along.field, (fun t x hx => (tends t x hx).of_le hk'), along.stats⟩

end

variable [Era] [EngineConfig]

/-- Main term predicted for the cost at the source, by detune. -/
@[expose] public def target (n : ℕ) : ℝ :=
  2 * reps * Real.sqrt (Era.cal.detune script ((n : ℤ) * reps))

omit [Bunched]
omit [SceneRadius] in
public theorem gains [Era.Valid] {U W : ℕ → ℝ}
    (hU : ((fun n => U (n+1) - U n - target n) =O[atTop] rr))
    (hW : Tendsto (fun n => W (n+1) - W n) atTop (𝓝 (χ * T))) :
    dials.Gains script U W :=
  ⟨⟨reps, congrArg (fun p : ℝ => reps * p) Era.Valid.aligned, hU⟩, hW⟩

/-- Preparation + pin estimate records all E witnesses for these metrics. -/
public theorem expansion [Target] [SceneOK] [Era.Valid]
    [Angular.Theory] [EGain.ActualAPI] {ge g : Bichar.Met} {G : Horizon} {o v depth}
    (hr : Ready ge g BaseStation.e G model o T χ v depth)
    (input : Angular.Input χ T s.B src sink SceneRadius.radius o v depth G.star)
    (tickets : HasTickets Era.cal script BaseStation.P BaseStation.e (lift ECore.Γ 0 src) g)
    (pin : SharpPin g G T (lift ECore.Γ 0 src) target) :
    ∃ X : Expansion, X.Valid dials script ge G := by
  let star : Angle := ⟨G.star, rad_eq_one.mp hr.basic.rad_star⟩
  obtain ⟨law, crease⟩ := Angular.Theory.depth (w := dials) (star := star) input rfl rfl
  have same : dials.scene = s :=
    congrArg (fun p => { s with P := p }) Era.Valid.aligned.symm
  refine ⟨⟨_, g, o, v, depth, star⟩, {
    stride := by rw [same]; exact ⟨reps, Stride.pos, rfl⟩
    scene := by rw [same]; exact ⟨_, Nat.le_add_left .., SceneOK.valid.toLocal⟩
    ready := by rw [same]; exact hr
    angular := by rw [same]; exact input
    beta_eq := by rw [same]; rfl
    slow_eq := by rw [same]; rfl
    star := rfl
    law := law
    crease := by rw [hr.along.flow]; exact crease
    tickets := by rw [same]; exact tickets
    actual := ?_ }⟩
  intro a ne
  obtain ⟨costs, hU, hW⟩ := EGain.ActualAPI.solve hr pin a.unit (fun e => ne (Subtype.ext e))
  exact ⟨costs, gains hU hW⟩

end

open Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff

sb_fix_matrix

open scoped Assembly.Target Assembly.Merger
open EGain Graph Merger Closed
open Stride SceneData Chambers

variable [Run] [BaseStation] [BaseOK] [Stride] [IField] [EField] [ITracks] [ETracks]

public lemma tame (sliced : ∀ p, Sliced (BaseStation.e p)) :
    ∀ᶠ n in atTop, Tame (ge n) (EField.e n) BaseStation.e T := by
  have hk : (2 : ℕ∞ω) ≤ order Run.r := by unfold order; norm_cast; omega
  filter_upwards [ETracks.reg, ETracks.regN] with n h1 h2
  exact
    { pos := T_pos
      regular := fun _ => ⟨(h1.1.of_le hk).contDiffAt, .of_forall h1.2⟩
      regular_g := fun _ => ⟨(h2.1.of_le hk).contDiffAt, .of_forall h2.2⟩
      regular_limit := fun p =>
        ⟨((ETracks.tends_stride n p).of_le hk).contDiffAt, .of_forall sliced⟩
      conformal := fun _ => ⟨_, Real.exp_pos _, rfl⟩
      tends := fun p => (ETracks.tends_stride n p).of_le hk }

lemma windows [ECore] [SceneData] [Era] [EngineConfig] [Era.Valid] (n : ℕ) :
    dials.Windows (gi n) (ge n) := by
  have hk : (4 : ℕ∞ω) ≤ order Run.r := by unfold order; norm_cast; omega
  unfold Dials.Windows
  rw [show dials.cal.P = BaseStation.P from Era.Valid.aligned.symm]
  refine ⟨BaseOK.period_i, fun i => IField.unit n (i * BaseStation.P), fun _ => IField.unit_pos ..,
    fun x h => ?_, fun x => ?_⟩
  · have hs : Tendsto (fun i => (n, i)) atTop deepI :=
      tendsto_deeper_of_snd tendsto_id
    have ht := lt_of_lt_of_le (neg_lt_zero.mpr IField.margin_pos) h.1
    have hx := (World.mem_disk.mp h.2).trans_lt
      (show World.rim < 0.1302 by norm_num [World.rim])
    exact (((ITracks.window ht hx).of_le hk).reindex hs :)
  · have hs : Tendsto (fun i : ℕ => (n, -(i : ℤ))) atTop deep :=
      tendsto_deeper_of_snd (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa using! ((ETracks.window x).of_le hk).reindex hs

variable [ECore] [SceneData] [SceneOK]
variable [SceneRadius] [SceneStride] [Bunched] [GoodStride] [SpeedAPI]
variable [Helpers] [BiGauge] [Passage] [PassageOK] [Merger.ModelOK]
variable [Lor.PathTheory] [BarrierAPI] [Block.API]

open EngineConfig

variable [EmitterStart] [Era] [EngineConfig] [ConfigValid] [Era.Valid]
variable [Angular.Theory] [EGain.ActualAPI]

attribute [local instance] control

public theorem makeKits [SharpPinLaw] [ControlOK] [Issue] [Emitter.Ready] [Emitter.AJGO] :
    Kits where
  have_kit := by
    filter_upwards [tame SceneOK.valid.sliced, PassageOK.graph.valid,
      SharpPinLaw.pin, Emitter.AJGO.success] with n met g hp jac
    rw [Merger.ModelOK.eq] at g
    obtain ⟨v, depth, hr, input⟩ := ready (by unfold Run.seamOrder; omega) g met
    obtain ⟨tickets, pin⟩ := hp _
      (g.brief.finitePast.mono (Iic_subset_Iio.mpr EField.o_pos))
      (fun t _ hx => (g.tends t hx).of_le (by norm_cast; unfold Run.seamOrder; omega))
      (GoodStride.station 0).null_src
    exact {
      firmware := ConfigValid.valid
      allows := ConfigValid.allows
      valid := ControlOK.valid
      stride := rfl
      decay := Emitter.Ready.d_eq
      aj := jac
      windows := windows n
      cert := expansion hr input tickets pin }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Obs.Stamp.makeKits

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Stamp
