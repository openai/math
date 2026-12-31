module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Voyage
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Fare
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Rudder.RudderCasting
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Rudder.Return
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FirstVariation.ForwardStability

/-!
# Price of the low reading

Paper III RF. We have the returned velocity and momentum and pressure
candidate; compare its predicted stress to the returned stress variation.
Price the response error in the primitive equation. Also get the recovery
bound on the leaf candidate.

We work at a budget covering the leaf defect, call price, and cleared
velocity — the output of the relay of our return to the cleared placement.
We assume no bound on the leaf velocity: we first estimate the returned
defects directly. These and the root comparison estimates enable the
stack stability argument.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates
open scoped OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FirstVariation

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Relay.Rudder

open Analysis.AsymptoticField Set Filter PressureFeedback SymbolAlgebra NonlinearStack
open DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params] {w : World Index} [Separated p]

namespace Cruise

open Screen
open FirstVariation (var base)
variable (P : Cruise w)

/-- Price paid for the root calculation. -/
abbrev rate := p.B 812.5

/-- Saving in the root comparison inputs. -/
abbrev saving := p.B 819

structure Charge (p₀ : Post) (l : Leaf) (u : Root) (f : FirstVariation.Fast w.box)
    (z : FirstVariation.Late w.box 16) (σ : ℝ) : Prop extends P.Reading p₀ l u f z where
  defect : P.final.vec.B (P.back l).defect (σ - p.B 847)
  cheap : P.price ≤ exp σ
  flow : P.g.Le u.v (exp σ)

/-! ## Fees -/

/-- On probe-quiet symbols we can go from any meter to any other. -/
lemma cross (i j r) :
    FirstVariation.CarryOn (A.Indep probe) (P.arena.meter i) r (P.arena.meter j) (r + exchange) :=
  fun _ c q => P.weaker j _ (P.stronger i r c q) q

lemma leaf_frequency :
    P.arena.tight.B (P.stack.ei (Fin.last _)) exchange := by
  change P.arena.tight.B (A.const (P.s.ell _)⁻¹) _
  rw [P.rig.ell]
  refine P.tighten _ ?_ (A.indep_const ..)
  change ‖A.const (D := w.box) _‖ ≤ exp _
  rw [A.norm_const, FinalInsertion.Master.ell, norm_inv, norm_cpowN, Real.exp_neg,
    inv_inv, Real.exp_le_exp, FinalInsertion.Master.toll, FinalInsertion.Master.gap, Fin.val_last]
  norm_num
  separate

lemma tariff {r} (h : A.GoodWeight w.box r) : (Stack.Tariff P.stack) (A.amp r) rate where
  prim _ _ k := (Gauge.B.amp_prim k h).mono (by lintrop [])
  dx i _ _ v k := (P.rig.dx_cost v h k i).mono (by lintrop [])

lemma tariff_plain : (Stack.Tariff P.stack) (plain w) rate :=
  by simpa only [A.amp_zero] using P.tariff (r := 0) (A.goodWeight_const ..)

open scoped FirstVariation in
lemma discount : (Stack.Discount P.stack) (plain w) (P.arena.low 0) rate where
  toTariff := P.tariff (P.arena.mean_good 0)
  product := FirstVariation.amp_product
  weaker k := FirstVariation.enter (by rf_rates P.arena [FirstVariation.spacing 0]) k

lemma tied {x y : DifferentialLayer.Vec w.Sym} {X Y} (a : Line x (aside X)) (b : Line y (aside Y))
    (m : Match P.g.toDesk X Y) {σ} (h : P.g.Le X (exp σ)) :
    (Gauge.Tie (plain w).vec) saving x y σ := by
  refine .of_left (by separate) (P.rig.paid a h) (P.rig.paid (line_sub b a) ?_).symm
  rw [sub_eq_add_neg σ, add_comm, Real.exp_add]
  exact m.near h

lemma frame_tie (l) : (Gauge.Tie (plain w).defo) saving ((P.back l).f 0) P.C rate := by
  rw [P.true_root]
  have e := P.rig.tiny
  have f := P.rig.cheap
  exact ⟨(e.mono (by separate)).of_sub (f.mono (by separate)), f.mono (by separate),
    e.mono (by separate)⟩

/-! ## Prices from defect return; preparing comparison -/

namespace Charge
variable {P} {p₀ : Post} {l : Leaf} {u : Root} {f : FirstVariation.Fast w.box}
  {z : FirstVariation.Late w.box 16} {σ : ℝ} (c : P.Charge p₀ l u f z σ)
include c

lemma scaled :
    P.final.vec.B (P.stack.ei (Fin.last _) • (P.back l).defect) (σ - p.B 846) :=
  ((P.priced c.candidate).product.smul_vec P.leaf_frequency c.defect).mono (by lintrop [])

lemma root_defect : (plain w).vec.B ((P.back l).d 0) (σ - saving) := by
  have k := P.priced c.candidate
  have e := (P.stronger last _).vec (k.d_bound c.scaled 0)
    (fun _ => P.quiet (i := 0) (k.pref_d 0 _))
  exact e.mono (by lintrop [])

lemma launch (i) :
    (P.arena.meter i).vec.B
      (FirstVariation.var ((P.back l).m i) - (P.back l).kick i) (σ - p.B 818) := by
  have k := P.priced c.candidate
  have b := k.m_bound i c.scaled
  cases i using Fin.lastCases with
  | last => exact b.mono (by lintrop [])
  | cast i =>
    refine ((P.cross last _ _).vec b ?_).mono (by lintrop [])
    rw [Replay.var_m, add_sub_cancel_left]
    have t := (Stack.Structure.pref_inv k.valid.toGood.toStructure _).smulV
      ((k.const_freq i.castSucc).pref _) (k.pref_d i.castSucc.succ)
    exact fun _ => P.quiet (i := i.succ) (t _)

lemma root_stress :
    (plain w).mat3.B (FirstVariation.base ((P.back l).stress 0)) (-saving) := by
  rw [(P.back l).base_stress]
  exact (P.wake c.candidate).root.mono (by separate)

lemma buffer :
    (P.back l).Buffered P.arena.tight (plain w) FirstVariation.fee FirstVariation.solverGap
      P.C (sound w u.v) σ saving rate where
  valid := P.good c.candidate
  tariff := P.tariff_plain
  ringGauge := (P.arena.plain_ok 0).ring.toRingGauge
  gain := by separate
  fee := by separate
  pref_f := ⟨fun _ _ => (P.pref_C.1 _ _).1, fun _ _ => (P.pref_C.2 _ _).1⟩
  pref_current_ref _ := (P.rig.pref (P.sounded c.response.v) _).1
  frame := P.frame_tie l
  flow := P.tied (P.true_velocity c.candidate) (P.sounded c.response.v) c.v
    ((c.v.cost _).mp c.flow)
  root_defect := c.root_defect
  tiny := c.root_stress

omit [Separated p] c in
lemma steer_eq :
    (Stack.steer (P.back l).s) P.C (sound w u.v) = P.steer u.v := rfl

lemma drive : (plain w).defo.B (P.steer u.v) (σ + Flight.driveFee) :=
  (c.buffer.driven steer_eq).mono (by lintrop [])

/-- The feedback condition: stress suppression gives early drive accuracy. -/
lemma feedback {x} (le : σ ≤ x)
    (h : (P.arena.low 0).mat3.B (FirstVariation.var ((P.back l).stress 0)) (x - saving)) :
    (P.arena.low 0).defo.B (FirstVariation.var ((P.back l).F 0) - (P.early u.v).F 0)
      (x - FirstVariation.target - 4 * FirstVariation.margin) := by
  rw [P.early_root]
  have b := c.buffer
  have b' : (P.back l).Buffered _ _ _ _ _ _ x _ _ :=
    { b with flow := b.flow.mono le, root_defect := b.root_defect.mono (by gcongr) }
  exact (b'.early P.discount h steer_eq).mono (by lintrop [])

/-- Thus we have the scripted trial on the cleared keel. -/
lemma trial :
    FirstVariation.Trial probe P.s.stack P.f.frame (FirstVariation.k last) P.rise P.seed P.pulse
      (P.early u.v) f z σ :=
  c.reads.trial σ c.cheap c.drive

lemma trial' :
    FirstVariation.Trial probe P.stack P.f.frame (FirstVariation.k last) P.rise P.seed P.pulse
      (P.early u.v) f z σ := by
  obtain ⟨k, m, h⟩ := c.trial
  exact ⟨{k with }, {m with }, h⟩

/-! ## Velocity admissibility -/

def draft : FirstVariation.Draft w.box where
  toArena := P.arena
  C := P.f.frame
  b := P.seed
  u := (P.back l).run (P.good c.candidate).exists_done.choose
  σ := σ
  pulse := P.pulse
  e := P.early u.v
  f := f
  l := z

def Eligible (P : Cruise w) (Y : DifferentialLayer.State w.Sym) : Prop :=
  DifferentialLayer.VPred P.Muted Y.1 ∧ DifferentialLayer.VPred (w.Sane probe) Y.1

lemma early_eligible (i) : Eligible P ((P.early u.v).X i) := by
  have facts := P.rig.ready.early c.varies
  exact ⟨P.lin_muted i (facts.X i).1 (c.trial.1.eqn i),
    fun j => Asymptotic.Prism.sane_indep P.rig.world probe ((facts.X_quiet i).1 j)⟩

lemma late_eligible (i) : Eligible P (z.X i) := by
  cases i using Fin.lastCases with
  | last =>
    exact ⟨c.reads.echo.1, fun j => Asymptotic.Prism.sane_indep P.rig.world probe
      (c.trial.2.1.X_quiet.1 j)⟩
  | cast i =>
    have facts := c.reads.facts
    exact ⟨P.lin_muted _ (facts.X i).1 (c.trial.2.1.eqn i),
      fun j => Asymptotic.Prism.sane_indep P.rig.world probe ((facts.X_quiet i).1 j)⟩

lemma error_eligible (i) :
    Eligible P (FirstVariation.var (c.draft.u.X i) - (c.draft.script i).2.2.2) := by
  have y := P.ideal i
  have x := Asymptotic.Prism.saneInv probe P.rig.ok i
  have e := c.early_eligible i
  have d := c.late_eligible i
  have safe : w.Sane probe (P.arena.scale i) := by
    rw [FirstVariation.Arena.scale, P.arena.freq, sq]
    exact Asymptotic.Prism.sane_mul probe (Asymptotic.Prism.sane_const probe _)
      (Asymptotic.Prism.sane_const probe _)
  have g : Eligible P ((if i = FirstVariation.last then c.draft.fast else 0).2.2.2) := by
    split
    · exact ⟨fun j => (c.reads.wave.1 j).2.2, fun j => (c.reads.wave.1 j).1⟩
    · exact ⟨y.zeroV, x.zeroV⟩
  constructor
  · exact y.subV ((P.good c.candidate).muted_V i)
      (y.addV (y.addV e.1 g.1) (y.smulV_left (P.arena.scale i) d.1))
  · exact x.subV (P.sane_V c.candidate i)
      (x.addV (x.addV e.2 g.2) (x.smulV safe d.2))

/-! ## The stability argument applies -/

lemma near (i) :
    FirstVariation.Near P.arena.tight (FirstVariation.base (c.draft.input i))
      (c.draft.center i + FirstVariation.seedAt c.draft.b i) accuracy := by
  have w := P.wake c.candidate
  constructor
  · change P.arena.tight.defo.B
      (FirstVariation.base ((P.back l).F i.castSucc) - (P.f.F i.castSucc + 0)) _
    rw [Replay.base_F, add_zero, P.f_eq]
    exact w.frame i
  · change P.arena.tight.mat3.B (FirstVariation.base ((P.back l).supplied i) - (0 + 0)) _
    rw [add_zero, sub_zero, (P.back l).base_supplied]
    exact w.supplied i
  · exact P.velocity i

lemma frame_quiet (i : Slot 16) :
    DifferentialLayer.DPred (A.Indep probe) (FirstVariation.var ((P.back l).F i.castSucc)) :=
  have k := (P.good c.candidate).pref_F i.castSucc
  ⟨fun _ _ => P.quiet (k.1 _ _).2, fun _ _ => P.quiet (k.2 _ _).2⟩

/-- Comparing the replay to Early + Fast + Late: stability inputs,
including the stress-to-deformation estimate `feedback`. -/
def scene : FirstVariation.Scene w.box where
  toDraft := c.draft
  trial := c.trial'
  seed := P.plays.seedOK
  done := (P.good c.candidate).exists_done.choose_spec
  center_ok i :=
    have ok : FirstVariation.Center P.arena.tight (c.draft.center i) Flight.centerFee :=
      ⟨rfl, P.centerF _, Gauge.zero _, Gauge.zero _, P.centerX _⟩
    ⟨ok.zero, ok.size.mono (by separate)⟩
  near := c.near
  pivot i := P.coercive i (c.error_eligible i).1 (c.error_eligible i).2
  CF_quiet := P.rig.ready.center.F_quiet _
  v_quiet := (P.rig.ready.center.X_quiet _).1
  F_quiet := c.frame_quiet _
  S_quiet i j := P.quiet ((P.good c.candidate).pref_S last.castSucc i j).2
  launch := c.launch
  feedback x le h := c.feedback le h

/-! ## Pressure error -/

lemma prediction :
    (plain w).mat3.B (FirstVariation.var ((P.back l).stress 0) - z.S 0) (σ - p.B 816) :=
  c.scene.accurate_stress

lemma stress_tie :
    (Gauge.Tie (plain w).mat3) saving (FirstVariation.var ((P.back l).stress 0)) (z.S 0)
      ((saving - p.B 816) + σ) :=
  have t : (plain w).mat3.B (z.S 0) ((saving - p.B 816) + σ) :=
    (FirstVariation.leave (fun _ _ _ _ => by unfold FirstVariation.after; split <;> lintrop [])).mat
      (c.trial.2.1.S_le 0)
  ⟨(c.prediction.mono (by lintrop [])).of_sub t, t, c.prediction.mono (by lintrop [])⟩

lemma transport (r) (h : (plain w).vec.B (P.back l).moment r) :
    (Gauge.Tie (plain w).vec) saving (P.back l).moment (sound w u.m) r :=
  have a := P.true_moment c.candidate
  P.tied a (P.sounded c.response.m) c.m ((P.rig.le_line a _).mp (plainV.mp h))

lemma error :
    P.g.Le (u.error P.g.toDesk P.e.CY) (exp (-p.B 815) * exp σ) := by
  have line := P.rig.discrepancy (P.sounded c.response.v) (P.sounded c.response.m) c.S
  have pref : DifferentialLayer.MPred ((P.back l).s.pref 0)
    (z.S 0) := fun i j => (c.reads.facts.S 0 i j).1
  rw [← P.rig.le_line line, ← Real.exp_add, ← plainV]
  exact (c.buffer.pressure c.transport (by separate) pref c.stress_tie rfl).mono (by lintrop [])

/-! ## Returning to the leaf -/

abbrev tail := p.B 845.2

lemma frame_to_final (i : Slot 16) :
    P.final.defo.B (FirstVariation.var ((P.back l).F i.castSucc)) (σ + tail) := by
  have r : (P.arena.meter i).defo.B (FirstVariation.var ((P.back l).F i.castSucc)) σ :=
    (c.scene.values i).1
  exact ((P.cross _ _ _).defo r (c.frame_quiet _)).mono (by lintrop [])

lemma voice_to_final (i : Slot 16) :
    P.final.vec.B (FirstVariation.var ((P.back l).V i)) (σ + tail) := by
  have r : (P.arena.meter i).vec.B (FirstVariation.var ((P.back l).V i)) σ :=
    (c.scene.values i).2.2.2.1
  cases i using Fin.lastCases with
  | last => exact r.mono (by lintrop [])
  | cast i =>
    exact ((P.cross _ _ _).vec r (fun j => P.quiet (i := i.succ)
      ((P.good c.candidate).pref_V i.castSucc j).2)).mono (by lintrop [])

lemma leaf : l.Costs P.g (exp (p.B 846) * exp σ) := by
  have k := P.priced c.candidate
  have root : P.final.vec.B ((P.back l).a 0) (σ + tail) :=
    (P.weaker last _).vec (c.buffer.velocity.left.mono (by lintrop []))
      (fun j => P.quiet (i := 0) (k.pref_a 0 j))
  have a := k.leaf_bound c.frame_to_final c.voice_to_final root
  have pulse : P.final.vec.B (P.back l).pulse σ := c.scene.fast_meter.2.2.1
  have m := k.k_bound (c.defect.mono (by lintrop [])) (pulse.mono (by lintrop [])) a
  rw [← Real.exp_add]
  exact ⟨P.outgoing (P.displays (P.k c.candidate)) m (Real.exp_le_exp.mpr (by lintrop [])),
    P.outgoing (P.displays (P.a c.candidate)) a (Real.exp_le_exp.mpr (by lintrop []))⟩

end Charge

open Topology

/-- The low read on either watch: response, equation error
and leaf recovery. See `Cruise.reading`, `Charge.error`, `Charge.leaf`. -/
theorem low : Low P.g P.b P.e.CY P.call := by
  intro p₀ l c d _ k
  obtain ⟨u, f, z, r⟩ := P.reading c
  refine ⟨u, r.response, fun X h₁ h₂ h₃ => ?_⟩
  have higher : ∀ᶠ Y in 𝓝[>] X,
      P.g.Le (u.error P.g.toDesk P.e.CY) (exp (-p.B 815) * Y) ∧
      l.Costs P.g (exp (p.B 846) * Y) := by
    refine mem_of_superset self_mem_nhdsWithin fun Y (h : X < Y) => ?_
    obtain ⟨σ, rfl⟩ : ∃ σ, Y = exp σ :=
      ⟨_, (Real.exp_log ((P.nonneg.trans h₁).trans_lt h)).symm⟩
    have dc : d ≤ exp (σ - p.B 847) := by
      rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
      exact h₂.trans h.le
    have charge : P.Charge p₀ l u f z σ :=
      ⟨r, P.incoming (P.defect c) k dc, P.playsPrice.trans (h₁.trans h.le),
       fun q hq => (h₃ q hq).trans h.le⟩
    exact ⟨charge.error, charge.leaf⟩
  have lim (a) : Tendsto (a * ·) (𝓝[>] X) (𝓝 (a * X)) :=
    (tendsto_id'.mpr nhdsWithin_le_nhds).const_mul a
  refine ⟨fun q hq => ge_of_tendsto (lim _) (higher.mono fun _ h => h.1 q hq), ?_⟩
  have pass {a v} (h : ∀ᶠ Y in 𝓝[>] X, P.g.Costs v (a * Y)) : P.g.Costs v (a * X) :=
    fun t ht x hx θ =>
      ⟨ge_of_tendsto (lim _) (h.mono fun _ m => (m t ht x hx θ).1),
       ge_of_tendsto ((lim _).const_mul _) (h.mono fun _ m => (m t ht x hx θ).2)⟩
  exact ⟨pass (higher.mono fun _ m => m.2.1), pass (higher.mono fun _ m => m.2.2)⟩

end Cruise

/-! ## Running both watches

Geometry, keys and call inputs give a cruise for each demand
of the voyage. For the skim we take a quiet play.
-/

variable {e : Ship} {g : Deck} {b : ℝ}
variable {s : Score w 16} {f : Flight w 16}

lemma nudge (P : Cruise w) : Nudge P.g P.call := by
  have z : P.f.Varies P.s 0 0 :=
    ⟨(P.rig.ok.stackLaws.left 0).zeroD, Cell.linBeta_zero _, by simp⟩
  obtain ⟨_, _, k⟩ := P.plays.echo _ z
  intro cheap t ht x hx θ
  have bill := (k.trial _ (P.playsPrice.trans cheap) (Gauge.zero _)).2.2.pulse_le
  rw [P.playsPulse _ hx t ht, P.rig.ell, FinalInsertion.Master.ell, norm_smul, norm_cpowN]
  refine (mul_le_mul_of_nonneg_left ((A.norm_vec_le ..).trans (plainV.mp bill))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  change -pitch + (FirstVariation.logSeed pitch + _) ≤ _
  unfold FirstVariation.logSeed
  lintrop []

abbrev silent (g : Deck) : SeedResponse.Play w 16 :=
  ⟨probe, g.lanes, FirstVariation.k last, (fun _ _ => FirstVariation.flat),
    0, g.stop, ⟨0, 0⟩, 0, fun _ _ _ => 0⟩

lemma silence (h : Rig e g b s f) :
    SeedResponse.Plays (silent g) s f := by
  have quiet := h.ok.indep_inv last probe
  have pitch : SeedResponse.Song (silent g) (0 : w.Sym) :=
    ⟨Asymptotic.Prism.sane_indep h.world probe quiet.zero, map_zero _, fun _ _ _ => rfl⟩
  have state : DifferentialLayer.SPred (SeedResponse.Song (silent g))
    (0 : DifferentialLayer.State w.Sym) :=
    ⟨fun _ => pitch, pitch⟩
  refine ⟨⟨Gauge.zero _, Gauge.zero _⟩, state, state.1, fun _ _ _ _ => rfl,
    fun _ => map_zero _, ?_⟩
  intro dF varies
  refine ⟨⟨0, 0⟩, ⟨fun _ => 0, fun _ => 0⟩, state, ⟨fun _ => pitch.2.2, pitch.2.2⟩,
    ?_, ?_, ?_⟩
  · exact ⟨fun _ => (h.ok.stackLaws.pref _).zeroS,
      fun _ => (h.ok.stackLaws.left _).zeroM, fun _ => quiet.zeroS⟩
  · intro x hx t _
    exact A.mat_zero _
  intro σ _ drive
  have k := h.ready.forward varies drive
  have le : σ + Flight.earlyFee ≤ σ + FirstVariation.fee := by lintrop []
  refine ⟨{ k with F_le := fun i => (k.F_le i).mono le, X_le := fun i => (k.X_le i).mono le },
    ?_, ?_⟩
  · exact ⟨fun _ => Cell.lin_zero ..,
      fun _ => Cell.linStress_zero ..,
      fun _ => Gauge.zero _, fun _ => Gauge.zero _, quiet.zeroS⟩
  have tone : DifferentialLayer.SPred (FirstVariation.tone probe)
    (0 : DifferentialLayer.State w.Sym) := ⟨fun _ => map_zero _, map_zero _⟩
  refine ⟨Gauge.zero _, tone, Gauge.zero _, Gauge.refl _, ?_, ?_, ?_⟩ <;>
    simp only [FirstVariation.both_zero, Cell.lin_zero,
      Prod.fst_zero, smul_zero, Cell.linStress_zero,
      FirstVariation.var_zero, sub_self]
  · exact tone
  · exact Gauge.zero _

/-- Issue a skim cruise, already on the short deck. -/
lemma skim (h : Rig e g b s f)
    {r} (ride : Carriage e g s f r) (keys : Keys e g g.stop s f)
    (delta : g.delta = fun _ => 1) (low : ∀ t ∈ g.span, ∀ x, e.rise t x = 0) :
    Low g b e.CY (Call.hush g.toDesk) := by
  refine Cruise.low ⟨⟨e, g, b, s, f, r, Call.hush g.toDesk, (fun _ _ => FirstVariation.flat), 0, 0,
    ⟨0, 0⟩, 0, fun _ _ _ => 0⟩, h, ride, keys, .inr ⟨rfl, rfl, delta, low⟩,
    silence h, le_rfl, le_rfl, ?_, ?_⟩
  · intro x _ t _
    change 0 = _ • w.pathV _ 0 t
    rw [World.pathV, A.vec_zero, smul_zero]
  · intro M S _ hk q hq
    obtain ⟨_, _, e⟩ := hk q.2 hq.2
    exact (e hq.1).symm

variable {w' : World Index}

lemma dispatched (P : Cruise w) :
    Nudge P.g P.call ∧ Low P.g P.b P.e.CY P.call :=
  ⟨nudge P, P.low⟩

lemma whole (ready : e.Ready g) (h : Rig e g b s f)
    {r} (ride : Carriage e g s f r) (keys : Keys e g g.stop s f)
    {seed : DifferentialLayer.Vec w'.Sym} {t c} (k : Offers e g seed s f t c)
    (tint : Tint r t.seed.state.1) (nonneg : 0 ≤ c.price) :
    Nudge g c ∧ Low g b e.CY c := by
  let d : Itinerary w :=
    ⟨e, g, b, s, f, r, c, t.rise, FirstVariation.seam, t.price, t.seed, t.pulse, t.ring⟩
  have play : d.play = t := by
    dsimp only [Itinerary.play, d]
    rw [← k.probe, ← k.lanes, ← k.stop, show FirstVariation.k last = t.k from k.k.symm]
  exact dispatched ⟨d, h, ride, keys, .inl ⟨rfl, k.rise, ready.delta, tint⟩,
    play.symm ▸ k.plays, nonneg, k.price, k.pulse, k.stress⟩

variable [NearlyInternal.ColKernelTheory]

/-- From workspace and nominal data, both watches at every
sufficiently high temporal rate: provide casts and clearance; with
keys, deliver the low reads (whole watch: given a matching offer
for a nonnegatively priced call; skim: hushed call). -/
public theorem watches {seed y v}
    (ready : e.Ready g) (o : Depot e g s f) (m : Manifest e g s f seed y v) :
    ∀ᶠ b in atTop, Voyage e g b s f seed := by
  filter_upwards [tables ready, eventually_ge_atTop w.bt] with b tables hb
  obtain ⟨_, t⟩ := tables.1
  refine ⟨t.pass.clearance, ?_, ?_⟩
  · obtain ⟨_, _, cast, h⟩ := t.castFlight o hb
    obtain ⟨_, ride, tint⟩ := h.carry m cast
    refine ⟨_, _, _, cast, fun keys play c k => whole ready h ride keys k
      (tint _ k.seed ?_)⟩
    rw [← k.lanes]
    exact fun q hq hl => funext fun i => (k.plays.writes.1 i).2.2 q hq hl
  · let d := g.skim e.early
    have sub : d.span ⊆ g.span := Icc_subset_Icc_right ready.early
    have m' : Manifest e d s f seed y v :=
      { m with
        root := fun _ hx _ ht => m.root _ hx _ (sub ht)
        leaf := fun _ hx _ ht => m.leaf _ hx _ (sub ht) }
    have o' : Depot e d s f :=
      { o with
        room := { o.room with times := sub.trans o.room.times }
        root := fun _ hx _ ht => o.root _ hx _ (sub ht)
        B := fun _ hx _ ht => o.B _ hx _ (sub ht) }
    obtain ⟨_, t⟩ := tables.2
    obtain ⟨_, _, cast, h⟩ := t.castFlight o' hb
    obtain ⟨_, ride, _⟩ := h.carry m' cast
    exact ⟨_, _, _, { cast with floor := { cast.floor with board := { cast.board with } } },
      fun keys => skim h ride ⟨keys.weak, keys.solo, keys.echo⟩ rfl
        (fun _ ht _ => ready.low _ _ ht.2)⟩

end PressureFeedback.Relay.Rudder

end

end OAI.MathematicalPhysics.NavierStokes
