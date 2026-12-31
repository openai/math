module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationLane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericGeneral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Cartoon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTrace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Detuned and generic reels: wiring to chamber calibration

Taking the geometry out of a clean trial and its generic limit
(the metric and channels of its station). Cf. Hb, Cj.

* `Ceiling`: the limiting geometry `sky` has all the marked
  properties (`Dome`, hence `Sky`).
* `ClearDay`: also the connector and cluster properties from
  general position.
* `Bindery`: working with a single master kit (`staple`), we can
  consistently identify the reel data and the mark readings,
  both in the generic limit and on trials. Every live trial yields
  reels satisfying `Raw`.

These are contracts at which we can drop many station inputs.
The specific output of `General` is used here for `ClearDay`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow
open Ultra Param Code Set Filter Geometry Bichar
open Hb hiding Phase
open Stab (Bench Stock Venue Scope Display Station Req generic factory IsTiny)
open Stab.Display (cmd)
open Generic
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

lemma Close.size {d : Dust} {x y : Hy ℝ} (c : Close d x y)
    (s : Std YY y) (h : Ev (y ≠ 0)) : x ≐[ly] 1 := by
  have a : y ≐[ly] 1 := by ugrow [h, s.level_bound, (s.map (·⁻¹)).level_bound]
  ugrow [a, c.real.tiny]

lemma Close.limit {d : Dust} {x y : Hy ℝ} (c : Close d x y) (s : Std YY y) : x ≲[ly] 1 := by
  ugrow [s.level_bound, c.real.tiny]

lemma std_node [Built] [BuiltOK] {n : Hy Node} (hn : Ev (n ∈ circuit.nodes)) : Std YY n :=
  (BuiltOK.std_layout.map (fun d => (d.nodes : Set Node))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) hn

/-! ## The fixed mark kit -/

structure Bind where
  job : Job
  kit : MarkKit

/-- The variable kit inputs. -/
structure Hue where
  g : Met
  z : Knob → ℝ
  u : Node → ℝ

def Hue.μ (h : Hue) (n : Node) := h.z (.speed n)
def Hue.offset (h : Hue) (n : Node) (e : End) := h.z (.offset n e)
def Hue.D (h : Hue) := opening h.z h.u

namespace Bind

variable (b : Bind) (h : Hue)

def read := b.kit.scan b.job h.g h.z h.u

def sample := b.kit.sample b.job h.g h.z h.u

def cell (n : Node) := (b.kit.setting n).cell h.g

def reader (x : Socket) := b.kit.reader x

def gem (n : Node) : Gem := ⟨b.cell h n, h.offset n, h.D n, h.μ n⟩

def screen := (b.read h).screen b.job h.g

def address := (b.read h).address

structure Run : Prop where
  works : b.kit.Works b.job 0
  top : b.job.tier = .top
  accepts : b.kit.Accepts b.job Stab.keyhole h.g h.z h.u
  detune : ∀ n ∈ b.job.c.nodes, (b.cell h n).chart.d = -(h.D n ^ 2)
  rows : ∃ tilt, (b.sample h).ZeroRows b.job tilt

structure Master (p : Program) : Prop extends b.Run h where
  zero : h.u = 0
  calibrated : (b.read h).Calibrated b.job h.g h.z
  represents : (b.read h).Represents b.job h.g h.z p
  spin : SpinOK b.job h.g p

section
variable {b h} {n : Node} {p : Program}

lemma Master.about (m : b.Master h p) (hn : n ∈ b.job.c.nodes) :
    (b.cell h n).About b.job.P h.g (p.bridge n) :=
  ⟨m.calibrated.pinned hn, m.represents.bridge _ hn⟩

namespace Run
variable (r : b.Run h)
include r

lemma valid (hn : n ∈ b.job.c.nodes) : (b.cell h n).Valid b.job.P h.g :=
  r.accepts.valid.cell _ hn

lemma pitch (hn : n ∈ b.job.c.nodes) : 0 < h.μ n :=
  r.accepts.valid.margins.speed _ hn

lemma spin (hn : n ∈ b.job.c.nodes) : (b.cell h n).Spins b.job.P h.g :=
  r.accepts.spinning r.works n hn

lemma pinch (hn : n ∈ b.job.c.nodes) :
    Pinched (b.job.d.rate n) b.job.d.gap b.job.P (b.cell h n).chart.blocks := by
  have t : (b.cell h n).chart.blocks ∈ (b.kit.setting n).win.tests :=
    interior_subset (r.valid hn).chart.dynamics.tests
  rw [r.works.tests _ hn] at t
  exact t r.top

lemma exponent [ReadingAPI] (hn : n ∈ b.job.c.nodes) :
    (b.cell h n).chart.exponent = b.job.d.rate n * b.job.P :=
  (div_eq_iff r.works.job.1.ne').mp (ReadingAPI.rate r.top r.rows.choose_spec hn)

lemma slip (hn : n ∈ b.job.c.nodes) {N : ℝ} (pos : 0 < N) (e : h.u n = N⁻¹) :
    (0 < h.D n ∧ h.D n ≤ (b.cell h n).win.bound) ∧
    N = Real.pi / h.D n + h.offset n .unstable - h.offset n .stable := by
  obtain ⟨-, d, d'⟩ := r.accepts.valid.range n hn
  have hd : 0 < h.D n := div_pos (mul_pos Real.pi_pos (e ▸ inv_pos.mpr pos)) d
  refine ⟨⟨hd, d'.le⟩, ?_⟩
  unfold Hue.offset Hue.D opening
  rw [div_div_eq_mul_div, e]
  field_simp
  ring

end Run

end

end Bind

/-! ## Smaller chambers -/

structure Dome (d : Scene) : Prop where
  marks : ∃ q r, MarkedGeo d.c d.P Sector.R d.g d.H q r d.p
  band : Cal.IBand d.H
  about {n} : n ∈ d.c.nodes → (d.cell n).About d.P d.g (d.p.bridge n)

namespace Dome
variable {d : Scene} (h : Dome d)
include h

lemma dag : DAG d.c d.P Sector.R d.g d.H d.p.bridge := by
  obtain ⟨_, _, m⟩ := h.marks; exact m.dag

lemma firm : Firm d :=
  ⟨⟨_, by norm_num [Sector.R], h.dag⟩, h.about⟩

lemma valid : d.c.Valid := by
  obtain ⟨_, _, m⟩ := h.marks; exact m.valid

lemma gap {t : ℝ} {x : V 3} (g : d.H.gap (tx t x) ≤ 0) : rad x < 0.104 := by
  unfold Sheet.gap at g
  rw [RadGraph.gap, sp_tx, sub_nonpos] at g
  exact g.trans_lt (h.band _ _).2

lemma bridge {n} (hn : n ∈ d.c.nodes) :
    Through d.g (tube 0.128) 0 ((d.cell n).dir 0) d.P := by
  rw [(h.about hn).center]
  refine ⟨(h.dag.bridge _ hn).lives, fun t _ => ?_⟩
  rw [tube, mem_ofPred, sp_tx]
  exact (h.gap (h.dag.inside _ hn t).le).trans (by norm_num)

omit h in
lemma signed_mem {e : End} {x y z : ℝ} (g : signed e x ≤ signed e y) (hz : z ∈ uIcc x y) :
    signed e x ≤ signed e z := by
  cases e
  · exact (uIcc_of_le g ▸ hz).1
  · exact neg_le_neg (show _ ∈ Icc y x from uIcc_of_ge (neg_le_neg_iff.mp g) ▸ hz).2

lemma socket [DAGAPI] {x} (hx : x ∈ d.c.sockets)
    {t : ℝ} (ht : signed x.side (d.p.time x.cord) ≤ signed x.side t) :
    Through d.g (tube 0.104) (d.p.time x.cord) (d.p.ray x.cord) t := by
  obtain ⟨_, _, m⟩ := h.marks
  refine ⟨((m.socket hx).through ht).lives, fun u hu => ?_⟩
  rw [tube, mem_ofPred, sp_tx]
  exact h.gap ((m.socket hx).gap (signed_mem ht hu))

end Dome

/-! ## The bindery -/

section

def hue [Bench] [Display] [Venue] (s : Station) : Hue :=
  ⟨(Venue.site s).i, (cmd s).knobs, (cmd s).slip⟩

variable [Bench] [Stock]

def refHue [Display] [Venue] : Hy Hue := hue generic

def trialHue [Display] [Venue] [UIdx] (τ : Trial) := hue (factory τ.req)

variable [Built] [Cal.Device]

def staple [Display] : Hy Bind :=
  let c := cmd generic
  let d := { c.job.d with gap := ι ^ 2, rate := bridgeRate }
  ⟨{ c.job with c := circuit, P := cal.P, d }, c.kit⟩

variable [Venue]

@[instance_reducible] def makeStone [Display] : Stone := ⟨fun s => staple.gem (hue s)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeStone

class Ceiling [Stone] : Prop where
  std : Std YY sky
  dome : Ev (Dome sky)

theorem makeSky [Stone] [Ceiling] : Sky := ⟨Ceiling.std, Ceiling.dome.mono Dome.firm⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeSky

class ClearDay [Stone] : Prop where
  clear : Ev sky.Clear
  off : Ev sky.NoCenter

variable [Display]
attribute [local instance] makeStone

variable [Cal.Program] [Scope]

/-- A high order of convergence around the bridge (also for the reader tests). -/
structure SharpReel [Scale] (r : Hy Reel) : Prop extends Raw r where
  spin : Ev (r.cell.Spins r.P r.g)
  cell_high : Ev (TendsCellAt (2 * J) (onFiber YY)
    (fun i (_ : ℝ) => (@r i).cell) (fun _ => r.base) 0)
  plot : Ev (∀ z ∈ tube 0.1327,
    PlotAt ↑(2 * J + 2) (onFiber YY) (fun i (_ : ℝ) => (@r i).g) (fun _ => r.ref) (0,z))

structure Leaf [Scale] (τ : Hy Trial) : Prop extends Hull τ where
  sharp {n : Hy Node} : Ev (n ∈ circuit.nodes) → SharpReel (reel τ n)
  speed {n : Hy Node} : Ev (n ∈ circuit.nodes) → Close .fine (reel τ n).μ (refHue.μ n)
  offset {n : Hy Node} : Ev (n ∈ circuit.nodes) → ∀ e : End,
    Close .fine ((reel τ n).offset e) (sky.offset n e)
  run : Ev (staple.Run (trialHue τ))
  sample : Ev (staple.sample (trialHue τ) = Colors.sample (factory τ.req))

class Bindery : Prop where
  std : Std YY staple
  ref_std : Std YY refHue
  master : Ev (staple.Master refHue sky.p)
  sample : Ev (staple.sample refHue = Colors.sample generic)
  leaf [Scale] {τ : Hy Trial} : Trial.Live τ → Leaf τ

end

/-! ## Station inputs -/

open Stab (KitLane SurfaceChannel Locker Procession labEnv Channel ChannelOK baseReq)
open Cal (SiteCore SiteData CoreSeed Device DeviceOK)

class Fit [Built] [CoreSeed] : Prop where
  circuit : Ev (labEnv.circuit = circuit)
  rate : Ev (labEnv.design.rate = bridgeRate)
  gap : Ev (labEnv.design.gap = ι ^ 2)

attribute [local instance] makeStone

section
variable [Bench] [Venue] [Display]

def bind (s : Station) : Bind := ⟨(cmd s).job, (cmd s).kit⟩

section
variable [SiteCore] [SiteData] [Scope] {s : Station} {env : Cal.Env} {q : Req} {P : ℝ}

lemma run_of (t : Locker env P s q) : (bind s).Run (hue s) where
  works := t.works.of_le (Nat.zero_le _)
  top := congrArg Job.tier t.job
  accepts := t.accepts
  detune := t.detune
  rows := ⟨_, t.rows⟩

lemma master_of [Cal.SiteAssets] (t : Locker env P s q)
    (k : Stab.Keyed env (Venue.site s) (cmd s)) (g : Cal.SiteGood env true (Venue.site s)) :
    (bind s).Master (hue s) (Venue.site s).program where
  toRun := run_of t
  zero := k.slip
  calibrated := by
    simp only [bind, hue, Bind.read, k.slip]
    exact k.mounted.calibrated
  represents := by
    simp only [bind, hue, Bind.read, k.slip]
    exact k.mounted.represents
  spin := by
    simp only [bind, k.job]
    exact g.spin

end

variable [Stock] [Built] [Device]

section
open scoped Ultra.UPar
variable [BuiltOK] [DeviceOK] [Stab.StockOK]

omit [Built] [Device] [BuiltOK] [DeviceOK] [Display] in
lemma std_day : Std YY day := Stab.StockOK.std_generic.map Venue.site

omit [Built] [Device] [BuiltOK] [DeviceOK] in
lemma std_ref : Std YY refHue := Stab.StockOK.std_generic.map hue

omit [Venue] in
lemma std_staple : Std YY staple := by
  have i : Std YY ι := by upar
  dsimp only [staple, circuit]
  change Std YY _
  ustd [i, BuiltOK.std_layout, std_bridgeRate, stdP, Stab.StockOK.std_generic]

lemma std_sky : Std YY sky := by
  change Std YY fun [i : UIdx] => (⟨circuit, day.program, day.i, day.shell.sheet, cal.P,
    staple.cell refHue, refHue.offset⟩ : Scene)
  unfold circuit
  ustd [BuiltOK.std_layout, std_day, std_staple, std_ref, stdP]

end

variable [SiteCore] [SiteData] [CoreSeed] [Channel] [Cal.Program] [Scope]
  [Fit] [KitLane]

lemma ref_bind : Ev (bind generic = staple) := by
  filter_upwards [KitLane.now, Fit.circuit, Fit.rate, Fit.gap] with _ w c r g
  simp only [bind, staple, w.base.job, ← c, ← r, ← g]
  rfl

theorem makeClearDay [Stab.General] : ClearDay := by
  have s : Ev (Stab.optics (cmd generic) day = sky) := by
    filter_upwards [KitLane.now, Fit.circuit] with _ w c
    have p : day.P = cal.P := w.base.site_period
    unfold Stab.optics
    have e : (cmd generic).job.c = circuit := (congrArg Job.c w.base.job).trans c
    rw [e, p]
    rfl
  exact ⟨filter_all _ => ¡s ▸ (¡Stab.General.optics).1,
    filter_all _ => ¡s ▸ (¡Stab.General.optics).2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeClearDay

variable [SurfaceChannel] [Cal.SiteAssets]

lemma master_day : Ev (staple.Master refHue sky.p) := by
  filter_upwards [KitLane.now, SurfaceChannel.now, ref_bind] with _ w g b
  rw [← b]
  exact master_of w.base w.keyed g.good

theorem makeCeiling [BuiltOK] [DeviceOK] [Stab.StockOK] [Cal.HeaderFace] : Ceiling where
  std := std_sky
  dome := by
    filter_upwards [KitLane.now, Fit.circuit, SurfaceChannel.now, master_day] with _ w c g m
    have marks := g.good.geo
    rw [w.base.site_period, c] at marks
    exact ⟨⟨_, _, marks⟩, g.good.header.front.band, m.about⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeCeiling

end

/-! ## Ticket factory motion -/

lemma cell_revise {I : Type} {m : ℕ} {l : Filter I} {C D : I → ℝ → Cell} {c : ℝ → Cell}
    (h : TendsCellAt m l C c 0) (e : C =ᶠ[l] D) : TendsCellAt m l D c 0 := by
  refine ⟨h.fixed, ?_, ?_⟩
  · filter_upwards [h.eventually_fixed, tendsto_fst.eventually e] with y a b
    rwa [← b]
  · refine ⟨fun _ g => (h.chart.coords _ g).congr ?_ .rfl,
      fun _ g => (h.chart.ray _ g).congr ?_ .rfl,
      fun _ g => (h.chart.step _ g).congr ?_ .rfl,
      fun _ g => (h.chart.gauge _ g).congr ?_ .rfl,
      fun f g i j => (h.chart.clock f g i j).congr ?_ .rfl⟩ <;>
      filter_upwards [tendsto_fst.eventually e] with y a <;> rw [a]

namespace Bind
variable (b : Bind) (m : ℕ) {I : Type}

/-- Smooth motion tests (no parameters). Use with the fixed kit. -/
structure Motion (l : Filter I) (u : I → Hue) (h : Hue) : Prop where
  metric : TendsMetric b.job (m + 12) (tube 0.1327) l (fun i => (u i).g) h.g
  cell : ∀ n ∈ b.job.c.nodes, TendsCellAt (m + 8) l (fun i (_ : ℝ) => b.cell (u i) n)
    (fun _ => b.cell h n) 0
  knobs : TendsKnobs b.job l (fun i => (u i).z) h.z
  slip : TendsSlip b.job l (fun i => (u i).u) 0

namespace Motion
variable {b m} {l : Filter I} {u : I → Hue} {h : Hue} (p : b.Motion m l u h)
  {n : Node} (hn : n ∈ b.job.c.nodes)
include p hn

lemma speed : Tendsto (fun i => (u i).μ n) l (𝓝 (h.μ n)) :=
  p.knobs (.speed n) (b.job.mem_keys.mpr (.inl hn))

lemma offset (e : End) :
    Tendsto (fun i => (u i).offset n e) l (𝓝 (h.offset n e)) :=
  p.knobs (.offset n e) (b.job.mem_keys.mpr (.inr hn))

lemma width : Tendsto (fun i => (u i).D n) l (𝓝 0) := by
  have k : Tendsto (fun i => (u i).u n) l (𝓝 0) := (p.slip _ hn).1
  simpa only [mul_zero, zero_div] using!
    (k.const_mul Real.pi).div
      ((k.mul ((p.offset hn .unstable).sub (p.offset hn .stable))).const_sub 1) (by simp)

end Motion
end Bind

section
variable [Bench] [Display] [Scope] [Venue] [SiteCore] [SiteData]

lemma motion [MarkAPI] {I : Type} {env : Cal.Env} {P : ℝ} {s : Station} {a : Req}
    {l : Filter I} {t : I → Station} {q : I → Req}
    (h : Procession env P s a l t q) :
    (bind s).Motion (2 * env.θ.J) l (fun i => hue (t i)) (hue s) where
  metric := (h.metric.of_le (by have := (cmd s).job.loss_bound; omega)).mono
    (fun _ h => lt_trans (b := (0.1327 : ℝ)) h (by norm_num))
  cell _ hn := (h.execute.detunePlot.cell _ hn).of_le (by omega)
  knobs := h.knobs
  slip := h.slip

structure BoundAt [Built] [Stock] [Device] [UIdx] (τ : Trial) : Prop where
  run : staple.Run (trialHue τ)
  sample : staple.sample (trialHue τ) = Colors.sample (factory τ.req)
  tilt : Tilt cal.P (bay τ).i (wind τ)
  slip (n : Node) : (trialHue τ).u n = (τ.N n.bank)⁻¹

lemma boundAt [Built] [Stock] [Device] [UIdx] {env : Cal.Env} {τ : Trial}
    (f : Locker env cal.P (factory τ.req) τ.req)
    (x : bind (factory τ.req) = staple)
    (h : ∀ n, τ.req.slip n = (τ.N n.bank)⁻¹)
    (r : ∀ x, Bichar.Regular (wind τ) x)
    (c : Ch.Carrier (wind τ) (Ch.blank τ))
    (e : ∀ i, Bichar.shift (cal.time i) (Ch.clip (Ch.clean τ)) = Ch.clip (Ch.clean τ)) :
    BoundAt τ := by
  have run : staple.Run (trialHue τ) := x ▸ run_of f
  have eq : EqOn (bay τ).i (Ch.picture (Ch.blank τ)) Ch.strip :=
    fun _ hz => f.surface.i _ (le_of_lt (lt_trans (b := (0.1327 : ℝ)) hz (by norm_num)))
  refine ⟨run, by rw [← x]; rfl, ⟨r, ?_, ?_, ?_, ?_⟩, fun n => (congrFun f.slip n).trans (h n)⟩
  · have ec := e 1
    rw [Calendar.time, Int.cast_one, one_mul] at ec
    unfold wind Ch.metric
    exact congrArg WJ.LC.met ec
  · exact fun z hz => (c.reg_picture hz).congr (eq.eventuallyEq_of_mem (Ch.isOpen_strip.mem_nhds hz))
  · exact funext run.accepts.periodic
  · intro z hz
    obtain ⟨a, ha, e⟩ := c.picture_rel hz
    exact ⟨_, inv_pos.mpr ha, by rw [eq hz, e, inv_smul_smul₀ ha.ne']⟩

end

/-! ## Extracting the composed estimates over a trial

The ordinary smooth convergence (`Motion`) is along the fiber
filter, with standard limit data. Therefore to each standard input
we can also get estimates at the actual trial. When passing a reel
family to such an ordinary convergence statement (e.g.
`TendsCellAt`), use equality of standard data on the fiber:
in `Motion` the kit is held fixed; in `TendsCellAt` for the reel,
the fiber family's reels are built using their *own* kits. -/

variable [Bench] [Display] [Scope] [Venue] [Built] [Stock] [Device] [Cal.Program]

structure Harvest [Scale] (τ : Hy Trial) : Prop where
  live : Trial.Live τ
  dome : Ev (Dome sky)
  master : Ev (staple.Master refHue sky.p)
  medium (o : Hy ℝ) : Medium o (wind τ)
  bound : Ev (BoundAt τ)
  motion : Ev (staple.Motion (2 * J) (onFiber YY) (fun _ : UIdx => trialHue τ) refHue)

variable [BuiltOK] [Stab.StockOK] [DeviceOK]

namespace Harvest
variable [Scale] {τ : Hy Trial} {n : Hy Node} (h : Harvest τ) (hn : Ev (n ∈ circuit.nodes))
include h

omit [BuiltOK] [Stab.StockOK] [DeviceOK] in
lemma hull : Hull τ where
  live := h.live
  medium := h.medium
  tilt := h.bound.mono BoundAt.tilt
  reg := h.motion.mono fun p => p.metric.base
  metric := h.motion.mono fun p z hz => (p.metric.tends z hz).of_le (by norm_cast; omega)

include hn

lemma offset (e : End) : Close .fine ((reel τ n).offset e) (sky.offset n e) := by
  have sn := std_node hn
  refine Close.of_fiber (by ustd [sn, std_sky]) ?_
  filter_upwards [h.motion, hn, sn.fiber_eq] with i p hn fe
  refine (p.offset hn e).congr' ?_
  filter_upwards [fe] with j eq
  change _ = (trialHue (@τ j)).offset (@n j) e
  rw [eq]

omit [DeviceOK] in
lemma speed : Close .fine (reel τ n).μ (refHue.μ n) := by
  have sn := std_node hn
  refine Close.of_fiber (by ustd [sn, std_ref]) ?_
  filter_upwards [h.motion, hn, sn.fiber_eq] with i p hn fe
  refine (p.speed hn).congr' ?_
  filter_upwards [fe] with j eq
  change _ = (trialHue (@τ j)).μ (@n j)
  rw [eq]

omit [Stab.StockOK] [DeviceOK] in
lemma width : (reel τ n).D ≺[ly] 1 := by
  have c : Close .fine (reel τ n).D 0 := by
    refine Close.of_fiber (.const _) ?_
    filter_upwards [h.motion, hn, (std_node hn).fiber_eq] with i p hn fe
    refine (p.width hn).congr' ?_
    filter_upwards [fe] with j eq
    change _ = (trialHue (@τ j)).D (@n j)
    rw [eq]
  simpa only [sub_zero] using c.real.tiny

lemma cell :
    Ev (TendsCellAt (2 * J + 8) (onFiber YY) (fun _ : UIdx => fun _ : ℝ => (reel τ n).cell)
      (fun _ => (reel τ n).base) 0) := by
  filter_upwards [h.motion, hn, (std_node hn).fiber_eq, std_staple.fiber_eq] with i p hn fe fs
  refine cell_revise (p.cell n hn) ?_
  filter_upwards [fe, fs] with j e s
  funext
  change _ = staple.cell (trialHue (@τ j)) (@n j)
  rw [e, s]

omit [Stab.StockOK] [DeviceOK] [BuiltOK] in
lemma slip : Ev (let r := reel τ n
    (0 < r.D ∧ r.D ≤ r.cell.win.bound) ∧
    r.N = Real.pi / r.D + r.offset .unstable - r.offset .stable) :=
  filter_all _ => (¡h.bound).run.slip ¡hn ¡(h.live.pos n.bank) ((¡h.bound).slip _)

lemma sharp [ReadingAPI] : SharpReel (reel τ n) where
  ok := h.live.ok
  std_P := stdP
  pos := .of_forall cal.P_pos
  std_rate := show Std YY (bridgeRate n) by ustd [std_node hn, std_bridgeRate]
  rate := filter_all _ => ⟨((¡bridgeRate_bounds) n).1, ((¡bridgeRate_bounds) n).2.1⟩
  cost := by
    filter_upwards [bridgeRate_bounds] with _ r using ⟨(r n).2.2.1, (r n).2.2.2.1⟩
  speed_pos := filter_all _ => (¡h.bound).run.pitch ¡hn
  speed := (h.speed hn).size (by ustd [std_node hn, std_ref])
    (filter_all _ => ((¡h.master).toRun.pitch ¡hn).ne')
  medium := h.medium
  regular := h.hull.tilt.mono Tilt.regular
  periodic := h.hull.tilt.mono fun p => Echo.periodic p.periodic
  conformal := h.hull.tilt.mono Tilt.conformal
  same := h.hull.tilt.mono fun p _ _ _ => p.same
  valid := filter_all _ => (¡h.bound).run.valid ¡hn
  D := h.width hn
  opening := (h.slip hn).left
  detune := filter_all _ => (¡h.bound).run.detune _ ¡hn
  exponent := filter_all _ => (¡h.bound).run.exponent ¡hn
  pinch := filter_all _ => (¡h.bound).run.pinch ¡hn
  slip := (h.slip hn).right
  duration := h.live.duration _
  offset e := (h.offset hn e).limit (by ustd [std_node hn, std_sky])
  std_ref := std_sky.map Scene.g
  std_base := show Std YY (sky.cell n) by ustd [std_node hn, std_sky]
  regular_ref := h.hull.reg
  pinned := filter_all _ => ((¡h.dome).about ¡hn).toPinned
  through := filter_all _ => (¡h.dome).bridge ¡hn
  pinch_base := filter_all _ => (¡h.master).toRun.pinch ¡hn
  fixed := .of_forall ⟨rfl, rfl⟩
  metric := h.hull.metric
  cell := (h.cell hn).mono fun c => c.of_le (by omega)
  spin := filter_all _ => (¡h.bound).run.spin ¡hn
  cell_high := (h.cell hn).mono fun c => c.of_le (by omega)
  plot := h.motion.mono fun p z hz => ((p.metric.dummy (by omega) (0 : ℝ)).plot z hz).of_le
    (by norm_cast; omega)

omit hn in
lemma leaf [ReadingAPI] : Leaf τ :=
  ⟨h.hull, fun hn => h.sharp hn, h.speed, h.offset, h.bound.mono BoundAt.run,
    h.bound.mono BoundAt.sample⟩

end Harvest

variable [SiteCore] [SiteData] [CoreSeed] [Channel]
  [Fit] [KitLane] [SurfaceChannel] [Cal.SiteAssets]
  [Cal.Fork] [Cal.CoreSeedOK] [ChannelOK]
  [Ch.Gait] [Ch.Master] [Ch.CartoonAPI] [MarkAPI] [Ceiling]

omit [BuiltOK] in
lemma harvest [Scale] {τ : Hy Trial} (h : Trial.Live τ) : Harvest τ := by
  have a := Ch.live_story h
  have m (o : Hy ℝ) : Medium o (wind τ) := (a.art o).medium
  refine ⟨h, Ceiling.dome, master_day, m, ?_, ?_⟩
  · have regular : Ev (∀ x, Bichar.Regular (wind τ) x) :=
      ev_forall.mpr fun _ => (m _).regular (.refl _)
    filter_upwards [KitLane.ticket h.tiny, KitLane.same h.tiny, ref_bind, h.slip,
      regular, a.carrier, a.echo] with _ t s b v r c e
    refine boundAt t ?_ v r c e
    rw [← b, bind, s.job, s.kit]
    rfl
  · filter_upwards [KitLane.family h.tiny, ref_bind] with _ p b
    rw [← b]
    exact motion p

theorem makeBindery [ReadingAPI] : Bindery where
  std := std_staple
  ref_std := std_ref
  master := master_day
  sample := by
    filter_upwards [ref_bind] with _ b
    rw [← b]; rfl
  leaf h := (harvest h).leaf

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeBindery

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
