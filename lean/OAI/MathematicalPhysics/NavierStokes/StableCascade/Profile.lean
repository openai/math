module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.OneSlotEstimatesCriterion
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Header
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Analysis.Calculus.LineDeriv.Basic


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages
open Analysis.AsymptoticField
open scoped FastCol DelayedFeedback.FastGL

private lemma Arrow.Reg.d_eq [Scale] {A B : VS} {f : A ⇝ B} {L : ℝ}
    (hf : f.Reg L) {x y} (h : f.At x y) : f.d x.val x.vel = y.vel := by
  rw [← hf.push h.ok]
  exact h.vel

wvariable Width

def gatherPorts : Rack.X →L[𝓡] Port.X := (Ball.Wire.gather BPort).run
def splitPorts : Port.X →L[𝓡] Rack.X := (Ball.Wire.dispatch BPort).run

open ContinuousLinearMap (fst snd proj)

/-- Insert a row into panel coordinates. -/
def injectRow : RowVS.X →L[𝓡] Panel.X :=
  .inr _ _ _

/-- Listen only to edge-zero k and the packet. -/
def listener : (KPort ×ₚ BPort).X →L[𝓡] RowVS.X :=
  let k := ((ContinuousLinearMap.single 𝓡 (fun _ : Budget.edge => KPort.X) 0)
    ∘L fst 𝓡 KPort.X BPort.X)
  ContinuousLinearMap.prod 0 (k.prod (ContinuousLinearMap.prod 0 (snd 𝓡 _ _)))

theorem injectRow_apply (r : RowVS.X) : injectRow r = (0, r) := rfl

theorem norm_injectRow (r : RowVS.X) : ‖injectRow r‖ = ‖r‖ := by
  rw [injectRow_apply, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

theorem ni_injectRow : NearlyInternal injectRow :=
  (NearlyInternalOn.const (0 : Switch.X)).prod NearlyInternalOn.id

theorem listener_apply (x : (KPort ×ₚ BPort).X) :
    listener x = (0, Pi.single 0 x.1, 0, x.2) := rfl

theorem ni_gatherPorts : NearlyInternal gatherPorts := (Ball.Wire.gather _).ni
theorem ni_splitPorts : NearlyInternal splitPorts := (Ball.Wire.dispatch _).ni
theorem norm_splitPorts : ‖splitPorts‖ ≤ 1 := (Ball.Wire.dispatch _).norm_le

wvariable Tests.Instrument

def pull : Rack.X →L[𝓡] Act.X :=
  Tests.extract ∘L proj (0 : Budget.edge) ∘L fst 𝓡 _ _

def unpin : RowVS.X →L[𝓡] Levers.X :=
  ContinuousLinearMap.prod ((fst 𝓡 _ _ ∘L fst 𝓡 _ _) - Tests.embed ∘L pull ∘L snd 𝓡 _ _)
    (snd 𝓡 _ _ ∘L fst 𝓡 _ _)

/-- Map panel input to play input, with offset subtraction. -/
def chart : Panel.X →L[𝓡] Head.X :=
  (fst 𝓡 _ _).prod ((unpin.prod (gatherPorts ∘L snd 𝓡 _ _)) ∘L snd 𝓡 _ _)

theorem chart_apply (q : Panel.X) :
    chart q = (q.1, (q.2.1.1 - Tests.embed (pull q.2.2), q.2.1.2), gatherPorts q.2.2) := rfl

wvariable Running

/-- Tap a slot output in panel coordinates. -/
def panelTap (m : Mode) (A : VS) (t : Film → Dot A.X) : Panel ⇝ A where
  Ok p := (game m).Enabled (chart p)
  out p := ((game m).tap A t).out (chart p)
  push p v := ((game m).tap A t).push (chart p) (chart v)

def supply (m : Mode) : Panel ⇝ Rack where
  Ok p := (game m).Enabled (chart p)
  out p := splitPorts ((panelTap m Port Film.give).out p)
  push p v := splitPorts ((panelTap m Port Film.give).push p v)

abbrev panelFee := Budget.fee 929.9

namespace Fixture
variable (p : Fixture)

def head : Head.X := chart p.panel

/-- Some valid play at this base input. -/
def Good : Prop := (game p.mode).Enabled p.head

def reel (v : Panel.X) : Film :=
  (game p.mode).play (p.head, chart v)

def tape (r : RowVS.X) : Film := p.reel (injectRow r)

def plant [Width.Poly] : DelayedFeedback.Plant space where
  dyn := (supply p.mode).d p.panel ∘L injectRow
  extract := Tests.extract
  embed := Tests.embed

def mic [Width.Poly] : DelayedFeedback.Sensor space :=
  (panelTap p.mode Mic Film.y).d p.panel ∘L injectRow ∘L listener

end Fixture

namespace Fixture.Good
variable {p : Fixture} (hp : p.Good)
include hp

theorem run (v) : Valid p.mode (p.reel v) :=
  ((Running.head p.mode).playable.spec (p.head, chart v) hp).1

theorem reel_head (v) : (p.reel v).head = (p.head, chart v) :=
  ((Running.head p.mode).playable.spec (p.head, chart v) hp).2

theorem valid (r) : Valid p.mode (p.tape r) :=
  hp.run _

theorem head (r) : (p.tape r).head = (p.head, chart (injectRow r)) :=
  hp.reel_head _

theorem eq_reel {f : Film} {v} (hf : Valid p.mode f) (e : f.head = (p.head, chart v)) :
    f = p.reel v :=
  Running.unique hf (hp.run v) (e.trans (hp.reel_head v).symm)

theorem eq_tape {f : Film} {r} (hf : Valid p.mode f)
    (e : f.head = (p.head, chart (injectRow r))) :
    f = p.tape r :=
  hp.eq_reel hf e

theorem hit {A : VS} {t} (ht : Offered p.mode A t) (v) :
    (panelTap p.mode A t).At (p.panel, v) (t (p.reel v)) := by
  have := ht.hit (hp.run v)
  change ((game p.mode).tap A t).At (p.reel v).head _ at this
  rw [hp.reel_head] at this
  exact this

theorem supply_hit (v) :
    (supply p.mode).At (p.panel, v)
      (splitPorts (p.reel v).give.val, splitPorts (p.reel v).give.vel) := by
  have h := hp.hit (Running.give p.mode) v
  exact ⟨hp, Prod.ext (congrArg splitPorts h.val) (congrArg splitPorts h.vel)⟩

theorem tape_out (r) :
    (supply p.mode).out p.panel = splitPorts (p.tape r).give.val :=
  (hp.supply_hit (injectRow r)).val

end Fixture.Good

/-- Full history readout for a row. -/
def Fixture.orders (p : Fixture) (r : RowVS.X) : Ball.Output :=
  let o := (p.tape r).give.vel
  ⟨o.1, o.2.1.1, o.2.1.2.1, o.2.1.2.2⟩

class PanelLaw : Prop where
  ni : NearlyInternal chart
  tap {m} {A} {t} : Offered m A t → (panelTap m A t).Reg panelFee
  regulated (m) : (supply m).Reg panelFee

variable [Width.Poly]

class ProbeLaw : Prop where
  stamp {p : Fixture} : p.Good → Ball.Stamp p.plant p.orders
  sense {p : Fixture} : p.Good → Ball.Sense p.mic
  tap_mic {p : Fixture} (h : p.Good) (r : RowVS.X) :
    DelayedFeedback.tap p.mic r.2 = (p.tape r).y.vel

theorem Fixture.Good.dyn [PanelLaw] {p : Fixture} (hp : p.Good) (r : RowVS.X) :
    p.plant.dyn r = splitPorts (p.tape r).give.vel :=
  (PanelLaw.regulated p.mode).d_eq (hp.supply_hit (injectRow r))

omit [Width.Poly] in
/-- Projection to the first K component of the residual, at a fixture
with zero input there. -/
theorem Fixture.Good.k0 {p : Fixture} (hp : p.Good) (hk : p.panel.2.2.1 0 = 0)
    (r : RowVS.X) :
    ‖MCad.segment (X := Col FrameRegistration.HighJet) 0 1 (p.tape r).give.val.1‖ ≤
      ‖(supply p.mode).out p.panel - p.panel.2.2‖ := by
  rw [← Age.split_zero]
  change ‖(splitPorts (p.tape r).give.val).1 0‖ ≤ _
  rw [← hp.tape_out r]
  generalize (supply p.mode).out p.panel = z
  have e : (z - p.panel.2.2).1 0 = z.1 0 :=
    show z.1 0 - p.panel.2.2.1 0 = _ by rw [hk, sub_zero]
  rw [← e]
  exact (norm_le_pi_norm _ _).trans (norm_fst_le _)

theorem Fixture.Good.plant_eq [PanelLaw] {p q : Fixture} (hp : p.Good) (hq : q.Good)
    (h : ∀ r, (p.tape r).give.vel = (q.tape r).give.vel) :
    p.plant = q.plant := by
  have e : p.plant.dyn = q.plant.dyn :=
    ContinuousLinearMap.ext fun r => by rw [hp.dyn r, hq.dyn r, h r]
  exact congrArg (fun d => DelayedFeedback.Plant.mk d Tests.extract Tests.embed) e

end StableCascade.RegularStages

/-! ## Sweep directions and the readiness certificate -/

namespace StableCascade.AssayBounds

open Analysis.AsymptoticField RegularStages Ball
open scoped FastCol DelayedFeedback.FastGL

variable [Params]

/-- Packet allowance, including all cargos. -/
abbrev purse := Real.exp (Expo.visc + 6 * Expo.memOrd)

lemma purse_mem [HarmonicTransfer.FarApart] : purse ∈ Set.Icc 1 (Budget.fee 930) := by
  constructor <;> trop []

variable [Scale] [Width] [Width.Poly] [Activation.Screens] [Tests.Instrument]

/-- Clamped-direction hypothesis (`Fixture.Good.case`). -/
def Sweep (c : Case BPort) (f : Film) : Prop :=
  f.head.vel =
    (0, (c.x - Tests.embed (Tests.extract c.k), c.u), c.k, (c.j, c.d, c.w), c.b)

namespace Sweep

variable {c : Case BPort} {f : Film} (h : Sweep c f)
include h

lemma vis : f.vis.vel = 0 :=
  congrArg (fun p : Head.X => p.1.1) h

lemma power : f.power.vel = 0 :=
  congrArg (fun p : Head.X => p.1.2) h

lemma x : f.x.vel = c.x - Tests.embed (Tests.extract c.k) :=
  congrArg (fun p : Head.X => p.2.1.1) h

lemma u : f.u.vel = c.u :=
  congrArg (fun p : Head.X => p.2.1.2) h

lemma k : f.k.vel = c.k :=
  congrArg (fun p : Head.X => p.2.2.1) h

lemma j : f.j.vel = c.j :=
  congrArg (fun p : Head.X => p.2.2.2.1.1) h

lemma d : f.d.vel = c.d :=
  congrArg (fun p : Head.X => p.2.2.2.1.2.1) h

lemma w : f.w.vel = c.w :=
  congrArg (fun p : Head.X => p.2.2.2.1.2.2) h

lemma packet : f.packet.vel = c.b :=
  congrArg (fun p : Head.X => p.2.2.2.2) h

end Sweep

variable [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet]
  [CapsuleExposure.Gates] [WakeConstruction.Palette]
    [Activation.Engine] [PortObservation.Op] [District]

/-- Stabilization hypothesis, earned even in perturbed slots. -/
class Resilient : Prop where
  near {p q : Fixture} : p.Good → Green p.mode p.head → q.Good →
    ‖q.plant.dyn - p.plant.dyn‖ ≤ (Budget.fee 933)⁻¹ →
    Ready purse q.plant

lemma Resilient.here [Resilient] {p : Fixture} (h : p.Good) (g : Green p.mode p.head) :
    Ready purse p.plant := by
  apply near h g h
  rw [sub_self, norm_zero]
  exact inv_nonneg.mpr (Real.exp_pos _).le

end StableCascade.AssayBounds

namespace StableCascade.RegularStages
open Analysis.AsymptoticField
open scoped FastCol DelayedFeedback.FastGL

wvariable Running Width.Poly

theorem Fixture.Good.case [Tests.Weight] [Tests.Meter] {p : Fixture} (hp : p.Good)
    (r : Ball.Case BPort) :
    AssayBounds.Sweep r (p.tape r) := by
  unfold AssayBounds.Sweep
  rw [Ball.extract_k, hp.head]
  rfl

end StableCascade.RegularStages

end

noncomputable section

/-! ## Panel prices -/

namespace StableCascade.RegularStages.Solver
open Analysis.AsymptoticField
open scoped FastCol DelayedFeedback.FastGL

section
wvariable Tests.Priced

theorem chart_ni : NearlyInternal chart := by
  let i : NearlyInternal (fun x : Panel.X => x) := NearlyInternalOn.id
  have hp := Tests.ni_extract.after (i.snd.snd.fst.apply 0)
  exact i.fst.prod
    (((i.snd.fst.fst.sub (Tests.ni_embed.after hp)).prod i.snd.fst.snd).prod
      (ni_gatherPorts.after i.snd.snd))

theorem chart_bound [HarmonicTransfer.FarApart] : ‖chart‖ ≤ gameFee := by
  have one : 1 ≤ gameFee := by trop []
  refine chart.opNorm_le_bound (zero_le_one.trans one) fun x => ?_
  rw [chart_apply]
  have h : ‖x‖ ≤ gameFee * ‖x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) one
  have rack := (norm_snd_le x.2).trans (norm_snd_le x)
  have levers := (norm_fst_le x.2).trans ((norm_snd_le x).trans h)
  refine max_le ((norm_fst_le x).trans h) <| max_le ?_
    (((Ball.Wire.gather BPort).bound x.2.2).trans (rack.trans h))
  refine max_le ?_ ((norm_snd_le x.2.1).trans levers)
  refine um_sub ((norm_fst_le x.2.1).trans levers) ?_
  let k := x.2.2.1 0
  have hk : ‖k‖ ≤ ‖x‖ :=
    (norm_le_pi_norm x.2.2.1 0).trans ((norm_fst_le x.2.2).trans rack)
  apply le_trans (Tests.embed.le_of_opNorm_le Tests.norm_embed (Tests.extract k))
  trop [Tests.extract.le_of_opNorm_le Tests.norm_extract k, hk]

end

public theorem stepPanel : WStep (Tests.Priced Running HarmonicTransfer.FarApart) (: PanelLaw) := by
  filter_upwards
  intros
  have ht {m A t} (h : Offered m A t) : (panelTap m A t).Reg panelFee := by
    have hc : (Arrow.clm chart : Panel ⇝ Head).Reg gameFee :=
      Arrow.reg_clm _ (by trop []) chart_ni chart_bound
    exact Arrow.reg_congr ((h.reg.comp hc).mono (by trop [] : gameFee * gameFee ≤ panelFee))
      (fun _ => ⟨fun k => ⟨trivial, k⟩, fun k => k.2⟩) rfl rfl
  refine ⟨chart_ni, ht, fun m => ?_⟩
  have hs : (Arrow.clm splitPorts : Port ⇝ Rack).Reg 1 :=
    Arrow.reg_clm _ le_rfl ni_splitPorts norm_splitPorts
  exact Arrow.reg_congr ((hs.comp (ht (Running.give m))).mono (one_mul _).le)
    (fun _ => ⟨fun k => ⟨k, trivial⟩, fun k => k.1⟩) rfl rfl

/-! ## Differentiating the coarse clock -/

open Set Filter Topology

/-- A predicate holds for all plays along a line in input space. -/
structure Along [Scale] {X : VS} {W : Type} (s : Script X W) (f : W) (P : W → Prop) :
    Prop where
  valid : s.Valid f
  line (a : 𝓡) (g) : s.Valid g →
    (s.input g).val = (s.input f).val + a • (s.input f).vel → P g

/-- Prefix laws at valid films pass to tape velocities by ordinary
directional differentiation. Test one linear output at a time. -/
theorem Along.zero [Scale] {X A : VS} {W : Type} [Nonempty W]
    {s : Script X W} {t : W → Dot A.X} {L : ℝ}
    {f P} (h : Along s f P) (ht : s.Exposed A t L)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] (test : A.X →L[𝓡] Y)
    (same : ∀ g, P g → test (t g).val = test (t f).val) :
    test (t f).vel = 0 := by
  let q := s.tap A t
  let x := (s.input f).val
  let v := (s.input f).vel
  let line (a : 𝓡) := x + a • v
  have d : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hx : q.Ok x := (ht.hit h.valid).ok
  have e : line 0 = x := by unfold line; rw [zero_smul, add_zero]
  have dq : HasDerivAt (q.out ∘ line) (q.d x v) 0 :=
    (ht.reg.hasFDerivAt hx).hasLineDerivAt v
  have ev : q.d x v = (t f).vel := ht.reg.d_eq (ht.hit h.valid)
  rw [← ev]
  apply (test.hasFDerivAt.comp_hasDerivAt _ dq).unique
  refine (hasDerivAt_const (0 : 𝓡) (test (t f).val)).congr_of_eventuallyEq ?_
  have ok : ∀ᶠ a in 𝓝 (0 : 𝓡), q.Ok (line a) :=
    d.continuousAt.eventually (ht.reg.isOpen.mem_nhds (e.symm ▸ hx))
  filter_upwards [ok] with a ha
  obtain ⟨g, hg, eg⟩ := ha
  change test (q.out (line a)) = _
  rw [← eg, (ht.hit hg).val]
  exact same g (h.line a g hg eg)

theorem keep [Scale] {Y : Type} [AddMonoid Y] [SMulWithZero 𝓡 Y]
    (a : 𝓡) (x : Y) {v : Y} (h : v = 0) : x + a • v = x := by
  rw [h, smul_zero, add_zero]

theorem keep_history [Scale]
    {X : Type} {E : ℕ → Type} [Model X E]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
    {s : Hyper ℝ} (a : 𝓡) (x : MCad X) {v : MCad X} (h : Ball.Quiet s v) :
    EqOn (x + a • v : MCad X) x (Ico 0 s) := by
  intro t ht
  rw [MCad.add_apply, MCad.smul_apply]
  exact keep a _ (h t ht)

section
wvariable Width

theorem listener_k (x : (KPort ×ₚ BPort).X) : (listener x).2.1 0 = x.1 := by
  simp only [listener_apply, Pi.single_eq_same]

theorem ni_listener : NearlyInternal listener := by
  have k : NearlyInternal (fun x : (KPort ×ₚ BPort).X => (Pi.single 0 x.1 : KEdges.X)) := by
    refine NearlyInternalOn.pi fun i => ?_
    by_cases hi : i = 0
    · subst i
      simp only [Pi.single_eq_same]
      exact NearlyInternalOn.id.fst
    · simp only [Pi.single_eq_of_ne hi]
      exact NearlyInternalOn.const _
  exact (NearlyInternalOn.const (0 : Levers.X)).prod
    (k.prod ((NearlyInternalOn.const (0 : JEdges.X)).prod NearlyInternalOn.id.snd))

theorem norm_listener (x : (KPort ×ₚ BPort).X) : ‖listener x‖ ≤ ‖x‖ := by
  rw [listener_apply, Prod.norm_mk, norm_zero, Prod.norm_mk, Pi.norm_single,
    Prod.norm_mk, norm_zero]
  exact max_le (norm_nonneg _) (max_le (norm_fst_le x) (max_le (norm_nonneg _) (norm_snd_le x)))

wvariable Running

open Ball
variable {p : Fixture}

theorem Along.quietJ {m : Mode} {f : Film} {P} (h : Along (game m) f P) {s : Hyper ℝ}
    (same : ∀ g, P g → ThroughJ s g.give.val.2.1 f.give.val.2.1) :
    Ball.Quiet s f.give.vel.2.1.1 ∧ Ball.Quiet s f.give.vel.2.1.2.1 ∧
      Ball.Quiet s f.give.vel.2.1.2.2 := by
  have give := (Running.give m).r.l
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact h.zero give.l (MCad.eval (X := Col FrameRegistration.HighJet) t)
      fun g pg => (same g pg).j ht
  · exact h.zero give.r.l (MCad.eval (X := 𝓡) t)
      fun g pg => (same g pg).d ht
  · exact h.zero give.r.r (MCad.eval (X := 𝓡) t)
      fun g pg => (same g pg).w ht

wvariable Tests.Meter Width.Poly

-- Before needing u, both y and the parent-bound history.
theorem early (hp : p.Good) (r : Case BPort) (hb : r.b = 0)
    (hk : Ball.Quiet delivery r.k) :
    (p.tape r).y.vel = 0 ∧
    Ball.Quiet delivery (p.orders r).j ∧ Ball.Quiet delivery (p.orders r).d ∧
      Ball.Quiet delivery (p.orders r).w := by
  have run : Along (game p.mode) (p.tape r) (fun g => Delivery g (p.tape r)) := by
    refine ⟨hp.valid r, ?_⟩
    intro a g hg e
    change g.head.val = (p.tape r).head.val + a • (p.tape r).head.vel at e
    apply Running.delivery hg (hp.valid r)
    have sweep := hp.case r
    unfold AssayBounds.Sweep at sweep
    rw [e, sweep]
    exact ⟨keep a _ rfl, keep a _ hb, keep_history a _ hk⟩
  exact ⟨run.zero (Running.offers p.mode).y (.id _ _) (fun _ h => h.y),
    run.quietJ (fun _ h => h.through)⟩

wvariable PanelLaw

theorem stamp (hp : p.Good) : Stamp p.plant p.orders where
  ni := ((PanelLaw.regulated p.mode).ni_d (x := p.panel) hp).after ni_injectRow
  extract := rfl
  embed := rfl
  realize c a := by rw [hp.dyn c]; exact ⟨rfl, rfl⟩
  delay c hb hk := (early hp c hb hk).2
  cut r s hs hx hu hb hk hj hd hw := by
    have one : 1 ≤ Age.dn s := by
      rw [← IV.Age.Clock.dn_zero Age.n]
      exact Age.good.dn_strict.monotone hs.1
    have e : Tests.extract r.k = 0 := by
      rw [← map_zero Tests.extract]
      exact Ball.extract_congr (fun t ht =>
        (hk t ⟨ht.1, ht.2.trans_le one⟩).trans (MCad.zero_apply _).symm)
    -- Since extract only reads this first interval, we still get zero
    -- velocity in the lever inputs to the game.
    have vel := hp.case r
    unfold AssayBounds.Sweep at vel
    rw [e, map_zero, sub_zero, hx, hu] at vel
    have run : Along (game p.mode) (p.tape r)
        (fun g => ThroughPort s (Age.dn s) g.give.val (p.tape r).give.val) := by
      refine ⟨hp.valid r, ?_⟩
      intro a g hg h
      change g.head.val = (p.tape r).head.val + a • (p.tape r).head.vel at h
      apply Running.cavity hg (hp.valid r) hs
      rw [h, vel]
      exact ⟨keep a _ rfl, keep a _ rfl,
        keep_history a _ hk, ⟨keep_history a _ hj, keep_history a _ hd, keep_history a _ hw⟩,
        keep a _ hb⟩
    obtain ⟨j, d, w⟩ := run.quietJ (fun _ p => p.j)
    refine ⟨fun t ht => ?_, j, d, w, ?_⟩
    · exact run.zero (Running.give p.mode).l
        (MCad.eval (X := Col FrameRegistration.HighJet) t) (fun _ h => h.k ht)
    · rw [hp.dyn r]
      exact run.zero (Running.give p.mode).r.r (.id _ _) (fun _ h => h.packet)

omit [Tests.Weight] [Tests.Meter] [Width.Poly] in
theorem hear_eq (hp : p.Good) (r : RowVS.X) :
    (panelTap p.mode Mic Film.y).d p.panel (injectRow r) = (p.tape r).y.vel :=
  (PanelLaw.tap (Running.offers p.mode).y).d_eq (hp.hit (Running.offers p.mode).y (injectRow r))

/-- Sensor derivative kills the early dark kernel on rows. -/
theorem kills (hp : p.Good) (r : Case BPort) (hb : r.b = 0)
    (hk : Ball.Quiet delivery (MCad.apply (X := Col FrameRegistration.HighJet) (r.2.1 0))) :
    (panelTap p.mode Mic Film.y).d p.panel (injectRow r) = 0 := by
  have le : delivery ≤ (1 : Hyper ℝ) := by unfold delivery; norm_num
  have quiet : Ball.Quiet delivery r.k :=
    fun t ht => (r.k_first t ⟨ht.1, ht.2.trans_le le⟩).trans (hk t ht)
  exact (hear_eq hp r).trans (early hp r hb quiet).1

/-- Thus the sensor suffices for the y direction of a whole row. -/
theorem hear (hp : p.Good) (r : RowVS.X) :
    DelayedFeedback.tap p.mic r.2 = (p.tape r).y.vel := by
  let x : (KPort ×ₚ BPort).X := (r.2.1 0, r.2.2.2)
  change (panelTap _ _ _).d _ (injectRow (listener x)) = _
  rw [← hear_eq hp, ← sub_eq_zero, ← map_sub, ← map_sub]
  exact kills hp _
    (show x.2 - r.2.2.2 = 0 from sub_self _)
    (by
      change Ball.Quiet delivery (MCad.apply (X := Col FrameRegistration.HighJet)
        ((listener x).2.1 0 - r.2.1 0))
      rw [listener_k, show x.1 = r.2.1 0 from rfl, sub_self]
      exact fun _ _ => MCad.zero_apply _)

theorem sensor [HarmonicTransfer.FarApart] (hp : p.Good) : Sense p.mic where
  ni := ((PanelLaw.tap (Running.offers p.mode).y).ni_d (x := p.panel) hp).after
    (ni_injectRow.after ni_listener)
  norm := by
    refine p.mic.opNorm_le_bound (Real.exp_pos _).le fun x => ?_
    apply le_trans ((PanelLaw.tap (Running.offers p.mode).y).norm_d_apply (x := p.panel) hp
      (injectRow (listener x)))
    rw [norm_injectRow]
    exact mul_le_mul (by trop []) (norm_listener x) (norm_nonneg _) (Real.exp_pos _).le
  delay k hk := kills hp (listener (k, 0)) rfl (by rwa [listener_k])

end

public theorem stepProbe : WStep (Running Tests.Meter PanelLaw HarmonicTransfer.FarApart Width.Poly)
    (: ProbeLaw) := by
  filter_upwards
  intros
  exact ⟨stamp, sensor, hear⟩

end StableCascade.RegularStages.Solver

end

end OAI.MathematicalPhysics.NavierStokes
