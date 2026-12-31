module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout

/-!
# Marking contracts

* `MarkAPI`: low-order consequences of valid readout,
  germ identities at marks, calibration implications,
  evaluating the mark kit (regularity/locality),
  persistence (passing between mounted marks and
  intrinsic `IsMarked`, including along convergent families),
  availability of arbitrarily narrow mark kits, repetition.
* `BuildMarkAPI`: can also get kits with `Ready`
  on construction.

The kit readings procedures take *plain* knob inputs and have outputs
on keys; values on inactive keys can be discarded. Detuning,
reading of red rates, spin are given as separate from evaluation
on rows. No restriction on `m` (= order through which the kit works).
All are for finite configurations; one uses a single kit working
through the required derivative budget.

See also Hb3.3, Hb6, Hc3, Hc7; Dials in Rig.
Abbreviations in comments: Source = red ray; bridges =
parabolic rays; protected rays are source and bridges, plus all
the socket rays as far as needed to join up to the bridges (in
infinite time).

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open _root_.Filter _root_.Set _root_.Matrix Code
open scoped Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false

/-! ## Basic indexing -/

/-- Change to the period for repetition. -/
def Job.repeatP (j : Job) (n : ℕ) : Job := {j with P := n * j.P}

namespace Readout

/-- Output data available before checking all open conditions. -/
structure Basic (r : Readout) (j : Job) (g : Met) (z : Knob → ℝ)
    (u : Node → ℝ) : Prop where
  red : ∃ rates, Frame.Red j.a j.P g r.source rates
  frames : FramesOK j g z r.source
  speed : ∀ n ∈ j.c.nodes, 0 < z (.speed n)

  cell : ∀ n ∈ j.c.nodes, (r.cell n).Valid j.P g
  range : ∀ n ∈ j.c.nodes, InRange z u n (r.cell n).win
  event : ∀ x ∈ j.c.sockets,
    (r.address x).event (r.socketCell j x) j.P g x.side =
      (r.sample j g z).event x.cord
  reads : ∀ x ∈ j.c.sockets,
    (r.address x).Reads (r.socketCell j x) j.P g x.side
      (opening z u (x.bridge j.c)) (r.raw x)

variable {r : Readout} {j : Job} {g : Met} {z : Knob → ℝ} {u : Node → ℝ} {p : Program}

theorem Valid.basic (h : r.Valid j g z u) : r.Basic j g z u :=
  ⟨h.red, h.frames, h.margins.speed, h.cell, h.range, h.event, h.reads⟩

theorem Basic.valid (h : r.Basic j g z u) (hm : (r.sample j g z).Margins j) :
    r.Valid j g z u :=
  ⟨h.red, h.frames, hm, h.cell, h.range, h.event, h.reads⟩

theorem Basic.periodic (h : r.Basic j g z u) : Function.Periodic g (tx j.P 0) :=
  let ⟨_, hr⟩ := h.red; hr.periodic

theorem Valid.periodic (h : r.Valid j g z u) : Function.Periodic g (tx j.P 0) :=
  h.basic.periodic

theorem Calibrated.pinned (h : r.Calibrated j g z)
    {n} (hn : n ∈ j.c.nodes) : (r.cell n).Pinned j.P g :=
  ⟨h.cell n hn, h.zero n hn, h.toValid.periodic⟩

end Readout

namespace MarkKit

variable {k : MarkKit} {j : Job} {m : ℕ} {g : Met} {z : Knob → ℝ} {u : Node → ℝ}
  {U V : Set (V 4)} {p : Program}

theorem Works.of_le (h : k.Works j m) {m'} (hm : m' ≤ m) : k.Works j m' where
  job := h.job
  setting n hn := {(h.setting n hn) with
    plot := fun hm' => (h.setting n hn).plot (by omega)}
  tests := h.tests
  spun := h.spun
  depth := h.depth
  seam := h.seam

theorem Works.coherent (h : k.Works j m) (g z u) :
    (k.scan j g z u).Coherent j := by
  intro x hx y hy _ he
  change (k.reader x).i = (k.reader y).i
  rw [h.seam x hx, h.seam y hy, he]

theorem Bridges.mono (h : k.Bridges j U g) (hs : U ⊆ V) : k.Bridges j V g :=
  ⟨h.pass, fun n hn => (h.keep n hn).trans (interior_mono hs)⟩

theorem Accepts.periodic (h : k.Accepts j U g z u) : Function.Periodic g (tx j.P 0) :=
  h.valid.periodic

theorem Accepts.spinning (h : k.Accepts j U g z u) (hw : k.Works j m) :
    (k.scan j g z u).Spinning j g :=
  fun n hn => hw.spun n hn (h.bridges.pass n hn)

theorem Accepts.mono (h : k.Accepts j U g z u) (hs : U ⊆ V) : k.Accepts j V g z u where
  bridges := h.bridges.mono hs
  safe f hf :=
    let r := h.safe f hf
    ⟨⟨r.1.lives, fun t ht => interior_mono hs (r.1.mem t ht)⟩, r.2⟩
  reader := h.reader
  within x hx y hy :=
    let r := h.within x hx y hy
    ⟨r.lives, fun t ht => interior_mono hs (r.mem t ht)⟩
  valid := h.valid

theorem Mounted.mono (h : k.Mounted j U g z p) (hs : U ⊆ V) : k.Mounted j V g z p :=
  ⟨h.accepts.mono hs, h.calibrated, h.represents⟩

end MarkKit

theorem IsMarked.periodic {j g p} (h : IsMarked j g p) :
    Function.Periodic g (tx j.P 0) :=
  let ⟨_, _, hr, _⟩ := h.realized; hr.toValid.periodic

/-! ## Low-order consequences -/

namespace Readout

/-- Consequences of readout validity (even without checking margins).
Screen positivity convention: in the write frame,
the screen axes are spatial column 1 and *minus* spatial column 2
(in scale units); see `Spin.frame`. -/
structure Geometry (r : Readout) (j : Job) (g : Met) (z : Knob → ℝ)
    (u : Node → ℝ) : Prop where
  regular : (r.sample j g z).Regular j.base
  sourceLives : ∀ t, Lives g 0 r.source t
  redScreen_pos : ∀ t,
    Spin.Pos (g (Frame.point g r.source t)) (ray g 0 r.source t).2 (redScreen g z r.source t)
  frame_col : ∀ a ∈ j.c.gates, ((r.sample j g z).frame a).col 0 = (rawFrame z a).col 0
  write_cov : ∀ a ∈ j.c.writes,
    ∃ c : ℝ, 0 < c ∧
      ((r.sample j g z).frame a)ᵀ *ᵥ
        cov g (z (.gateTime a)) (ray g 0 r.source (z (.gateTime a))) = c • Hb.red
  grad_U : ∀ x ∈ j.c.sockets,
    grad ((r.sample j g z).U x) ((r.sample j g z).event x.cord) =
      z (.speed (x.bridge j.c)) • cov g (cordTime z x.cord)
        ((r.address x).loaded (r.socketCell j x) j.P g x.side (opening z u (x.bridge j.c)))
  direction : ∀ x ∈ j.c.sockets,
    let s := r.sample j g z
    r.direction j g x =
      normed (sp (s.event x.cord), sp (grad (s.U x) (s.event x.cord)))
  screen_pos : ∀ x ∈ j.c.sockets,
    Spin.Pos (g ((r.sample j g z).event x.cord)) (r.direction j g x).2 (r.screen j g x)

end Readout

/-- Echo copies of a set. -/
def echoes (P : ℝ) (S : Set (V 4)) : Set (V 4) :=
  {y | ∃ n : ℤ, ∃ x ∈ S, x + tx (n * P) 0 = y}

/-- Consequences for the intrinsic data. -/
structure MarkedPaths (j : Job) (g : Met) (p : Program) : Prop where
  sourceLives : ∀ t, Lives g 0 p.source t
  red : Frame.Red j.a j.P g p.source (Frame.read j.a j.P g p.source)
  bridgeLives : ∀ n ∈ j.c.nodes, ∀ t, Lives g 0 (p.bridge n) t
  socketLives : ∀ x ∈ j.c.sockets, ∀ t ∈ p.half x,
    Lives g (p.time x.cord) (p.ray x.cord) t
  ray : ∀ w ∈ j.c.cords, rad (p.ray w).2 = 1
  protectedReg : ∀ y ∈ protectedRays j.c g p, Regular g y
  closed : IsClosed (echoes j.P (protectedRays j.c g p))
  compact (a b : ℝ) : IsCompact (echoes j.P (protectedRays j.c g p) ∩ {y | y 0 ∈ Icc a b})

/-! ## Regularity and locality -/

/-- Local smoothness on a footprint. -/
def MetricOn (n : ℕ) (U : Set (V 4)) (g : Met) : Prop :=
  ∀ y ∈ U, Regular g y ∧ ContDiffAt ℝ n g y

section

variable (k : MarkKit) (j : Job)

/-- Agreement of the kit results. For locality use together with
acceptance. -/
structure MarkKit.Matches (g g' : Met) (z z' : Knob → ℝ) (u u' : Node → ℝ) : Prop where
  sample : (k.sample j g z u).Agrees (k.sample j g' z' u') j
  cell : ∀ n ∈ j.c.nodes, (k.setting n).cell g = (k.setting n).cell g'
  detune : ∀ n ∈ j.c.nodes, k.detune j g n = k.detune j g' n
  source : k.source j g = k.source j g'
  red : k.red j g = k.red j g'
  address : ∀ x ∈ j.c.sockets,
    (k.scan j g z u).address x = (k.scan j g' z' u').address x
  direction : ∀ x ∈ j.c.sockets,
    (k.scan j g z u).direction j g x = (k.scan j g' z' u').direction j g' x
  linkSpin : ∀ e ∈ j.c.links, k.linkSpin j g z u e = k.linkSpin j g' z' u' e
  eval {v v'} (h : EqOn v v' ↑j.tilts) {r} (hr : r ∈ j.rows) :
    k.eval j g z u v r = k.eval j g' z' u' v' r

end

/-! ## Local reading -/

namespace MarkKit

variable (k : MarkKit) (j : Job) (g : Met)

/-- Moving the endpoint off the event. -/
def pick (x : Socket) (y : V 4) : Address :=
  (k.reader x).address (k.socketCell j g x) j.P g x.side y

def screen (x : Socket) (y : V 4) : Spin.Pair :=
  (k.pick j g x y).screen (k.socketCell j g x) j.P g x.side

structure Active (z : Knob → ℝ) (u : Node → ℝ) (x : Socket) (y : V 4) : Prop where
  pass : (k.reader x).Pass (k.socketCell j g x) j.P g x.side y
  optical : Optical g ((k.sample j g z u).U x) y
  grad_U :
    grad ((k.sample j g z u).U x) y =
      z (.speed (x.bridge j.c)) • cov g (y 0)
        ((k.pick j g x y).loaded (k.socketCell j g x) j.P g x.side (opening z u (x.bridge j.c)))
  direction :
    (k.pick j g x y).direction (k.socketCell j g x) j.P g x.side =
      normed (sp y, sp (grad ((k.sample j g z u).U x) y))

end MarkKit

/-! ## Plot variables -/

section

variable {ι : Type} (k : MarkKit) (j : Job)

/-- Convergence of the knobs in use. -/
def TendsKnobs (l : Filter ι) (z : ι → Knob → ℝ) (z₀ : Knob → ℝ) : Prop :=
  ∀ a ∈ j.keys, Tendsto (fun i => z i a) l (𝓝 (z₀ a))

def TendsSlip (l : Filter ι) (u : ι → Node → ℝ) (u₀ : Node → ℝ) : Prop :=
  ∀ n ∈ j.c.nodes, Tendsto (fun i => u i n) l (𝓝 (u₀ n)) ∧ ∀ᶠ i in l, 0 ≤ u i n

theorem tendsSlip_zero (l : Filter ι) : TendsSlip j l (fun _ => 0) 0 :=
  fun _ _ => ⟨tendsto_const_nhds, .of_forall fun _ => le_rfl⟩

structure TendsMetric (n : ℕ) (U : Set (V 4)) (l : Filter ι) (g : ι → Met) (g₀ : Met) : Prop where
  tends : ∀ y ∈ U, TendsCAt n l g g₀ y
  base : ∀ y ∈ U, Regular g₀ y
  sliced : ∀ y ∈ U, ∀ᶠ x in l ×ˢ 𝓝 y, Sliced (g x.1 x.2)
  periodic : Function.Periodic g₀ (tx j.P 0)
  eventuallyPeriodic : ∀ᶠ i in l, Function.Periodic (g i) (tx j.P 0)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def TendsKnobsAt (n : ℕ) (l : Filter ι) (z : ι → E → Knob → ℝ)
    (z₀ : E → Knob → ℝ) (a : E) : Prop :=
  ∀ b ∈ j.keys, TendsCAt n l (fun i y => z i y b) (fun y => z₀ y b) a

structure MetricPlot (n : ℕ) (U : Set (V 4)) (l : Filter ι)
    (g : ι → E → Met) (g₀ : E → Met) (a : E) : Prop where
  plot : ∀ y ∈ U, PlotAt n l g g₀ (a,y)
  periodic : ∀ᶠ x in 𝓝 a, Function.Periodic (g₀ x) (tx j.P 0)
  eventuallyPeriodic : ∀ᶠ x in l ×ˢ 𝓝 a, Function.Periodic (g x.1 x.2) (tx j.P 0)

variable (m : ℕ) (U : Set (V 4)) (l : Filter ι)
  (g : ι → E → Met) (g₀ : E → Met) (z : ι → E → Knob → ℝ) (z₀ : E → Knob → ℝ)
  (u : ι → Node → ℝ) (u₀ : Node → ℝ) (a : E)

namespace MarkKit

structure DetunePlot : Prop where
  bridges : ∀ᶠ x in 𝓝 a, k.Bridges j U (g₀ x)
  eventually_bridges : ∀ᶠ x in l ×ˢ 𝓝 a, k.Bridges j U (g x.1 x.2)
  detune : ∀ n ∈ j.c.nodes,
    TendsCAt m l (fun i x => k.detune j (g i x) n) (fun x => k.detune j (g₀ x) n) a
  cell : ∀ n ∈ j.c.nodes,
    TendsCellAt m l (fun i x => (k.setting n).cell (g i x))
      (fun x => (k.setting n).cell (g₀ x)) a

/-- Execution at smooth order `m`. This will apply with data through order
`m` for knobs and tilts (order `m + job.loss` for metric).
The slip variables must be fixed w.r.t. differentiation. -/
structure Execution : Prop where
  accepts : ∀ᶠ x in 𝓝 a, k.Accepts j U (g₀ x) (z₀ x) u₀
  eventually_accepts : ∀ᶠ x in l ×ˢ 𝓝 a, k.Accepts j U (g x.1 x.2) (z x.1 x.2) (u x.1)
  regular : ∀ᶠ x in 𝓝 a, (k.sample j (g₀ x) (z₀ x) u₀).Regular j
  eventually_regular : ∀ᶠ x in l ×ˢ 𝓝 a,
    (k.sample j (g x.1 x.2) (z x.1 x.2) (u x.1)).Regular j
  detunePlot : DetunePlot k j (m + j.depth + 20) U l g g₀ a
  source : TendsCAt m l (fun i x => k.source j (g i x))
    (fun x => k.source j (g₀ x)) a
  red : TendsCAt m l (fun i x => k.red j (g i x))
    (fun x => k.red j (g₀ x)) a
  sample : TendsSampleAt j m l
    (fun i x => k.sample j (g i x) (z i x) (u i))
    (fun x => k.sample j (g₀ x) (z₀ x) u₀) a
  address : ∀ w ∈ j.c.sockets,
    TendsCAt m l (fun i x => ((k.scan j (g i x) (z i x) (u i)).address w).x)
      (fun x => ((k.scan j (g₀ x) (z₀ x) u₀).address w).x) a

  direction : ∀ w ∈ j.c.sockets,
    TendsCAt m l
      (fun i x => (k.scan j (g i x) (z i x) (u i)).direction j (g i x) w)
      (fun x => (k.scan j (g₀ x) (z₀ x) u₀).direction j (g₀ x) w) a
  linkSpin : ∀ e ∈ j.c.links,
    TendsCAt m l (fun i x => k.linkSpin j (g i x) (z i x) (u i) e)
      (fun x => k.linkSpin j (g₀ x) (z₀ x) u₀ e) a
  eval {v v₀} (hv : TendsTiltsAt j m l v v₀ a) {r} (hr : r ∈ j.rows) :
    TendsCAt m l (fun i x => k.eval j (g i x) (z i x) (u i) (v i x) r)
      (fun x => k.eval j (g₀ x) (z₀ x) u₀ (v₀ x) r) a

  -- also at moving endpoint
  pick : ∀ w ∈ j.c.sockets, TendsCAt (m + j.depth : ℕ) l
    (fun i x => (k.pick j (g i x.1) w x.2).x)
    (fun x => (k.pick j (g₀ x.1) w x.2).x)
    (a, (k.sample j (g₀ a) (z₀ a) u₀).event w.cord)
  screen : ∀ w ∈ j.c.sockets, TendsCAt (m + j.depth : ℕ) l
    (fun i x => k.screen j (g i x.1) w x.2)
    (fun x => k.screen j (g₀ x.1) w x.2)
    (a, (k.sample j (g₀ a) (z₀ a) u₀).event w.cord)
  active : ∀ w ∈ j.c.sockets, ∀ᶠ x in 𝓝 (a, (k.sample j (g₀ a) (z₀ a) u₀).event w.cord),
    k.Active j (g₀ x.1) (z₀ x.1) u₀ w x.2
  eventually_active : ∀ w ∈ j.c.sockets,
    ∀ᶠ x in l ×ˢ 𝓝 (a, (k.sample j (g₀ a) (z₀ a) u₀).event w.cord),
      k.Active j (g x.1 x.2.1) (z x.1 x.2.1) (u x.1) w x.2.2

  sample_more (hz : TendsKnobsAt j (m + j.depth) l z z₀ a) :
    TendsSampleAt j (m + j.depth) l
      (fun i x => k.sample j (g i x) (z i x) (u i))
      (fun x => k.sample j (g₀ x) (z₀ x) u₀) a

end MarkKit

end

/-! ## Building narrow mark kits -/

structure Aperture where
  U : Set (V 4)
  keep : Node → Set (V 4)
  dirs : Node → Set Bichar.Phase
  guard : Socket → Set (V 4)
  minDepth : ℕ
  maxWing : ℝ

/-- Convenience for requesting just a common footprint. -/
def Aperture.simple (U : Set (V 4)) : Aperture :=
  ⟨U, fun _ => univ, fun _ => univ, fun _ => univ, 0, 1⟩

structure Aperture.Open (a : Aperture) (j : Job) (g : Met) (p : Program) : Prop where
  rays : protectedRays j.c g p ⊆ interior a.U
  keep : ∀ n ∈ j.c.nodes, ∀ t ∈ Icc 0 j.P, p.bridgePoint g n t ∈ interior (a.keep n)
  dirs : ∀ n ∈ j.c.nodes, a.dirs n ∈ 𝓝 (p.bridge n)
  guard : ∀ x ∈ j.c.sockets, ∀ t ∈ p.half x,
    p.point g x.cord t ∈ interior (a.guard x)
  pos : 0 < a.maxWing

theorem Aperture.open_simple {j : Job} {g p U}
    (h : protectedRays j.c g p ⊆ interior U) : (simple U).Open j g p := by
  refine ⟨h, ?_, fun _ _ => univ_mem, ?_, one_pos⟩ <;> simp [simple]

structure MarkKit.Built (k : MarkKit) (j : Job) (m : ℕ)
    (a : Aperture) (g : Met) (z : Knob → ℝ) (p : Program) : Prop where
  works : k.Works j m
  mounted : k.Mounted j a.U g z p
  seed : k.seed = p.source
  keep : ∀ n ∈ j.c.nodes, (k.setting n).keep ⊆ a.keep n
  dirs : ∀ n ∈ j.c.nodes, ∀ g', (k.setting n).pass g' →
    ∀ u, ‖u‖ ≤ (k.setting n).win.outer → ((k.setting n).cell g').dir u ∈ a.dirs n
  guard : ∀ x ∈ j.c.sockets,
    (k.reader x).within (k.socketCell j g x) j.P g x.side (interior (a.guard x))
  depth : a.minDepth ≤ k.depth
  wing : ∀ x ∈ j.c.sockets, ‖((k.scan j g z 0).address x).x.2‖ < a.maxWing

/-! ## Privacy

Quiet perturbations. With the kit fixed (as opposed to just the intrinsic
marks), we retain exact values at certain indices. This is finer than
the locality lemma with the footprint U.

-/

/-- Agreement, along bridges, the source, and logic events;
asking preservation for a chosen set W of sockets. -/
structure Quiet (j : Job) (p : Program) (W : Set Socket)
    (g g' : Met) : Prop where
  bridges : ∀ n ∈ j.c.nodes, ∀ t ∈ Icc 0 j.P, g =ᶠ[𝓝 (p.bridgePoint g n t)] g'
  red : ∀ t ∈ Icc 0 j.P, g =ᶠ[𝓝 (Frame.point g p.source t)] g'
  logic : ∀ a ∈ j.c.emitters, g =ᶠ[𝓝 (logicEvent p.knob a)] g'
  socket : ∀ x ∈ j.c.sockets, x ∈ W → ∀ t ∈ p.half x, g =ᶠ[𝓝 (p.point g x.cord t)] g'

def Row.shielded (W : Set Socket) : Row → Prop
  | .root e => .link e .stable ∈ W
  | .link e _ => ∀ s, .link e s ∈ W
  | .phase a _ => .arm a ∈ W
  | .write a _ => ∀ i, .arm (.into ⟨a,i⟩) ∈ W
  | .rate .. | .metric .. => True

structure MarkKit.Private (k : MarkKit) (j : Job) (W : Set Socket)
    (g g' : Met) (z : Knob → ℝ) : Prop where
  detune : ∀ n ∈ j.c.nodes, k.detune j g' n = 0
  bridge : ∀ n ∈ j.c.nodes, ((k.setting n).cell g').dir 0 = ((k.setting n).cell g).dir 0
  rate : ∀ n ∈ j.c.nodes, (k.sample j g' z 0).rate n = (k.sample j g z 0).rate n
  source : k.source j g' = k.source j g
  red : k.red j g' = k.red j g
  gate : ∀ a ∈ j.c.gates, (k.sample j g' z 0).gate a = (k.sample j g z 0).gate a
  frame : ∀ a ∈ j.c.gates, (k.sample j g' z 0).frame a = (k.sample j g z 0).frame a
  v : j.tier = .top → ∀ a ∈ j.c.writes,
    (k.sample j g' z 0).v a =ᶠ[𝓝 ((k.sample j g z 0).gate a)] (k.sample j g z 0).v a
  U : ∀ x ∈ j.c.sockets, x ∈ W →
    (k.sample j g' z 0).U x =ᶠ[𝓝 ((k.sample j g z 0).event x.cord)] (k.sample j g z 0).U x
  eval : ∀ r ∈ j.rows, r.shielded W → k.eval j g' z 0 0 r = k.eval j g z 0 0 r

/-! ## The contract -/

def Knob.localChart : Knob → Prop
  | .chart .. | .quotient .. => True
  | _ => False

open MarkKit

class MarkAPI : Prop where
  /- Low-order consequences and geometry -/
  geometry {j : Job} {r : Readout} {g z u}
      (hj : j.Good) (h : r.Basic j g z u) :
    r.Geometry j g z u
  /-- Higher-order sample conditions, with the required regularity. -/
  regular {j : Job} {r : Readout} {g z u}
      (hj : j.Good) (h : r.Basic j g z u)
      (he : ∀ w ∈ j.c.cords, ContDiffAt ℝ j.depth g ((r.sample j g z).event w))
      (hU : ∀ x ∈ j.c.sockets, ContDiffAt ℝ j.depth
        ((r.sample j g z).U x) ((r.sample j g z).event x.cord))
      (hr : j.tier = .top → Frame.RayReg j.P g r.source j.loss) :
    (r.sample j g z).Regular j
  /-- At zero tilt and vanishing rows, record the rays.
  This includes getting just one ray at each link, by phase matching. -/
  represents {j : Job} {r : Readout} {g z u}
      (hj : j.Good) (h : r.Basic j g z u)
      (h0 : (r.sample j g z).ZeroRows j 0) (p) :
    r.Represents j g z (r.update j g z p)
  event {j : Job} {r : Readout} {g z u p} (h : r.Basic j g z u)
      (hp : r.Represents j g z p) {w} (hw : w ∈ j.c.cords) :
    (r.sample j g z).event w = p.event w
  update {j : Job} {r : Readout} {g z p} (hp : r.Represents j g z p) :
    r.update j g z p = p
  linkSpin_unit {j : Job} {r : Readout} {g z u}
      (hj : j.Good) (h : r.Basic j g z u)
      (h0 : (r.sample j g z).ZeroRows j 0) {e} (he : e ∈ j.c.links) :
    ‖r.linkSpin j g z e‖ = 1

  /-- Write readings only use germs along the red ray. -/
  write_local {j : Job} {r r' : Readout} {g g' z u u'}
      (hj : j.Good)
      (h : r.Basic j g z u) (h' : r'.Basic j g' z u')
      (he : r.source = r'.source)
      (hr : j.tier = .top → Frame.RayReg j.P g r.source j.loss)
      (hg : ∀ t ∈ Icc 0 j.P, g =ᶠ[𝓝 (Frame.point g r.source t)] g') {a} (ha : a ∈ j.c.writes) :
    let s := r.sample j g z
    let s' := r'.sample j g' z
    s.gate a = s'.gate a ∧ s.frame a = s'.frame a ∧ s.scale a = s'.scale a ∧
      (j.tier = .top → s.v a =ᶠ[𝓝 (s.gate a)] s'.v a)

  /- Intrinsic properties of programs -/
  paths {j : Job} {g p} (hm : IsMarked j g p) :
    MarkedPaths j g p
  /-- Uniqueness including phase germs. -/
  intrinsic {j : Job} {r r' : Readout} {g z z' p}
      (hj : j.Good)
      (hc : r.Calibrated j g z) (hp : r.Represents j g z p)
      (hc' : r'.Calibrated j g z') (hp' : r'.Represents j g z' p) :
    (r.sample j g z).Agrees (r'.sample j g z') j
  spin_iff {j : Job} {r : Readout} {g z p} (hj : j.Good)
      (hc : r.Calibrated j g z) (hp : r.Represents j g z p)
      (hk : r.Coherent j) (hs : r.Spinning j g) :
    SpinOK j g p ↔ SpinsSeparated j.c (r.linkSpin j g z)
  base {j : Job} {g p} (hm : IsMarked j g p) :
    IsMarked j.base g p ∧ (SpinOK j g p → SpinOK j.base g p)

  /- Mounting and use of the kit -/
  mounted {j : Job} {k : MarkKit} {m U g z p}
      (hw : k.Works j m) (h : k.Mounted j U g z p) :
    IsMarked j g p
  solve {j : Job} {k : MarkKit} {m U g z}
      (hw : k.Works j m) (ha : k.Accepts j U g z 0)
      (hd : ∀ n ∈ j.c.nodes, k.detune j g n = 0)
      (he : ∀ r ∈ j.rows, k.eval j g z 0 0 r = 0) (p) :
    k.Mounted j U g z ((k.scan j g z 0).update j g z p)
  regular_kit {j : Job} {k : MarkKit} {m U g z u}
      (hw : k.Works j m) (ha : k.Accepts j U g z u)
      (hr : MetricOn j.loss (interior U) g) :
    (k.sample j g z u).Regular j
  event_in {j : Job} {k : MarkKit} {m U g z u}
      (hw : k.Works j m) (ha : k.Accepts j U g z u) {w} (hc : w ∈ j.c.cords) :
    (k.sample j g z u).event w ∈ interior U
  protected_in {j : Job} {k : MarkKit} {m U g z p}
      (hw : k.Works j m) (h : k.Mounted j U g z p) :
    protectedRays j.c g p ⊆ echoes j.P (interior U)

  /- Independence and locality -/
  inactive {j : Job} {k : MarkKit} {m U g z z' u u'}
      (hw : k.Works j m) (ha : k.Accepts j U g z u)
      (hz : EqOn z z' ↑j.keys) (hu : EqOn u u' ↑j.c.nodes) :
    k.Accepts j U g z' u' ∧ k.Matches j g g z z' u u'
  /-- Gauge-polynomial knobs affect the sample literally only via its z field. -/
  aux (k : MarkKit) (j : Job) (g u) {z z'}
      (hz : ∀ i : Knob, ¬ i.localChart → z i = z' i) :
    k.scan j g z u = k.scan j g z' u ∧
      k.sample j g z' u = {k.sample j g z u with z := z'} ∧
      k.linkSpin j g z' u = k.linkSpin j g z u
  fit {j : Job} {k : MarkKit} {m U g z u}
      (hw : k.Works j m) (ha : k.Accepts j U g z u) :
    ∃ K, IsCompact K ∧ K ⊆ interior U ∧ k.Accepts j K g z u
  localized {j : Job} {k : MarkKit} {m U g g' z u}
      (hw : k.Works j m) (ha : k.Accepts j U g z u)
      (hr : j.tier = .top → Frame.RayReg j.P g (k.source j g) j.loss)
      (hp : Function.Periodic g' (tx j.P 0)) (hg : EqOn g g' (interior U)) :
    k.Accepts j U g' z u ∧ k.Matches j g g' z z u u
  mount_congr {j : Job} {k : MarkKit} {m U g g' z z' p}
      (hw : k.Works j m) (ha : k.Mounted j U g z p)
      (ha' : k.Accepts j U g' z' 0) (he : k.Matches j g g' z z' 0 0) :
    k.Mounted j U g' z' p
  /- Execution of the readings in smooth families -/
  detune_plot {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {j : Job} {k : MarkKit} {m U} {l : Filter ι}
      {g : ι → E → Met} {g₀} {a : E}
      (hw : k.Works j m) (ha : k.Bridges j U (g₀ a))
      (hg : ∀ y ∈ interior U, PlotAt (m + 60 : ℕ) l g g₀ (a,y)) :
    DetunePlot k j m U l g g₀ a
  execute {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {j : Job} {k : MarkKit} {m U} {l : Filter ι}
      {g : ι → E → Met} {g₀} {z z₀ u u₀} {a : E}
      (hw : k.Works j m)
      (ha : k.Accepts j U (g₀ a) (z₀ a) u₀)
      (hg : MetricPlot j (m + j.loss) (interior U) l g g₀ a)
      (hz : TendsKnobsAt j m l z z₀ a)
      (hu : TendsSlip j l u u₀) :
    Execution k j m U l g g₀ z z₀ u u₀ a

  /- Existence and applications of mounting -/
  build {j : Job} {g p a} (hm : IsMarked j g p)
      (hr : MarkReg j.loss j.c g p) (ha : Aperture.Open a j g p) (m : ℕ) :
    ∃ k z, Built k j m a g z p
  intrinsic_regular {j : Job} {r : Readout} {g z p} (hm : IsMarked j g p)
      (hr : MarkReg j.loss j.c g p)
      (hc : r.Calibrated j g z) (hp : r.Represents j g z p) :
    (r.sample j g z).Regular j
  repeatP {j : Job} {g p} (hm : IsMarked j g p)
      (hr : MarkReg j.loss j.c g p) {n : ℕ} (hn : 0 < n) :
    IsMarked (j.repeatP n) g p ∧ (SpinOK j g p → SpinOK (j.repeatP n) g p)
  congr {j : Job} {g g' p} (hm : IsMarked j g p)
      (hr : MarkReg j.loss j.c g p) (hp : Function.Periodic g' (tx j.P 0))
      (hg : ∀ y ∈ protectedRays j.c g p, g =ᶠ[𝓝 y] g') :
    IsMarked j g' p ∧ (SpinOK j g p → SpinOK j g' p) ∧
      protectedRays j.c g' p = protectedRays j.c g p

  /- Persistence -/
  /-- Producing a near program. When the readings are zero use `solve`,
  which says it is mounted. -/
  tendsto_update {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
      {g : ι → Met} {g₀ z z₀ p}
      (hw : k.Works j m) (hm : k.Mounted j U g₀ z₀ p)
      (hg : TendsMetric j j.loss (interior U) l g g₀)
      (hz : TendsKnobs j l z z₀) :
    Tendsto (fun i => (k.scan j (g i) (z i) 0).update j (g i) (z i) p) l (𝓝 p)
  eventually_accepts {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
      {g : ι → Met} {g₀ z z₀ u u₀}
      (hw : k.Works j m) (ha : k.Accepts j U g₀ z₀ u₀)
      (hg : TendsMetric j j.loss (interior U) l g g₀)
      (hz : TendsKnobs j l z z₀) (hu : TendsSlip j l u u₀) :
    ∀ᶠ i in l, k.Accepts j U (g i) (z i) (u i)
  /-- Uniform behavior into the tails, and persistence of spin,
  on sequences obtained as above. -/
  tail {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
      {g : ι → Met} {g₀ z z₀ p p₀}
      (hw : k.Works j m) (hm : k.Mounted j U g₀ z₀ p₀)
      (hg : TendsMetric j j.loss (interior U) l g g₀)
      (hz : TendsKnobs j l z z₀)
      (hi : ∀ᶠ i in l, k.Mounted j U (g i) (z i) (p i)) :
    ProgramBundle j l g p p₀ ∧
      (SpinOK j g₀ p₀ → ∀ᶠ i in l, SpinOK j (g i) (p i))
  /-- With uniform tails, convergence keeps marks in any kit
  mounted at the reference mark. -/
  recover {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
      {g : ι → Met} {g₀ z₀ p p₀}
      (hw : k.Works j m) (hm : k.Mounted j U g₀ z₀ p₀)
      (hg : TendsMetric j j.loss (interior U) l g g₀)
      (hp : Tendsto p l (𝓝 p₀))
      (hi : ∀ᶠ i in l, IsMarked j (g i) (p i)) (hb : ProgramBundle j l g p p₀) :
    ∃ z, TendsKnobs j l z z₀ ∧ ∀ᶠ i in l, k.Mounted j U (g i) (z i) (p i)
  /-- Upper continuity of protected rays, given convergence with uniform tails. -/
  upper {ι : Type} {j : Job} {l : Filter ι} {g : ι → Met} {g₀ p p₀}
      (hm : IsMarked j g₀ p₀)
      (hg : TendsMetric j 2 (protectedRays j.c g₀ p₀) l g g₀)
      (hp : Tendsto p l (𝓝 p₀))
      (hi : ∀ᶠ i in l, IsMarked j (g i) (p i)) (hb : ProgramBundle j l g p p₀)
      {S} (hs : protectedRays j.c g₀ p₀ ⊆ interior S) :
    ∀ᶠ i in l, protectedRays j.c (g i) (p i) ⊆ echoes j.P S
  /-- Intrinsic openness of the spin condition (with uniform tails). -/
  spin_open {ι : Type} {j : Job} {U} {l : Filter ι} {g : ι → Met} {g₀ p p₀}
      (hm : IsMarked j g₀ p₀) (hs : SpinOK j g₀ p₀)
      (hU : protectedRays j.c g₀ p₀ ⊆ interior U)
      (hg : TendsMetric j j.loss U l g g₀)
      (hp : Tendsto p l (𝓝 p₀))
      (hi : ∀ᶠ i in l, IsMarked j (g i) (p i)) (hb : ProgramBundle j l g p p₀) :
    ∀ᶠ i in l, SpinOK j (g i) (p i)
  /-- Quiet perturbations in a fixed kit, not shrinking the kit. -/
  privacy {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
      {g : ι → Met} {g₀ z p W}
      (hw : k.Works j m) (hm : k.Mounted j U g₀ z p)
      (hg : TendsMetric j j.loss (interior U) l g g₀)
      (hq : ∀ᶠ i in l, Quiet j p W g₀ (g i)) :
    ∀ᶠ i in l, k.Private j W g₀ (g i) z

class BuildMarkAPI [Skill] : Prop where
  build {j : Job} {g p a} (hm : IsMarked j g p)
      (hr : MarkReg j.loss j.c g p) (ha : Aperture.Open a j g p) (m : ℕ) :
    ∃ k z, Built k j m a g z p ∧ k.Ready j

/-! ## Plot convenience -/

theorem Job.loss_bound (j : Job) : j.depth + 150 ≤ j.loss := by
  unfold Job.loss; omega

section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {j : Job} {U W : Set (V 4)} {m n : ℕ} {l : Filter ι}

section

variable {g : ι → Met} {g₀ : Met}

theorem TendsMetric.mono (h : TendsMetric j m U l g g₀) (hs : W ⊆ U) :
    TendsMetric j m W l g g₀ where
  tends _ hy := h.tends _ (hs hy)
  base _ hy := h.base _ (hs hy)
  sliced _ hy := h.sliced _ (hs hy)
  periodic := h.periodic
  eventuallyPeriodic := h.eventuallyPeriodic

theorem TendsMetric.of_le (h : TendsMetric j m U l g g₀) (hn : n ≤ m) :
    TendsMetric j n U l g g₀ :=
  {h with tends := fun y hy => (h.tends y hy).of_le (Nat.cast_le.mpr hn)}

theorem TendsMetric.dummy (h : TendsMetric j m U l g g₀) (hm : 2 ≤ m) (a : E) :
    MetricPlot j m U l (fun i _ => g i) (fun _ => g₀) a where
  plot y hy := plotAt_dummy (h.tends y hy) (h.base y hy) (by
    filter_upwards [(h.tends y hy).eventually_contDiffAt (k := 2) (by exact_mod_cast hm)
      (by simp), (h.sliced y hy).eventually_snd] with x hc hs
    exact ⟨hc, hs⟩) a
  periodic := .of_forall fun _ => h.periodic
  eventuallyPeriodic := tendsto_fst.eventually h.eventuallyPeriodic

theorem TendsKnobs.dummy {z : ι → Knob → ℝ} {z₀} (h : TendsKnobs j l z z₀) (m) (a : E) :
    TendsKnobsAt j m l (fun i _ => z i) (fun _ => z₀) a :=
  fun _ hb => tendsCAt_const (h _ hb)

end

section

variable {g : ι → E → Met} {g₀ : E → Met} {a : E}

theorem MetricPlot.mono (h : MetricPlot j m U l g g₀ a) (hs : W ⊆ U) :
    MetricPlot j m W l g g₀ a :=
  {h with plot := fun _ hy => h.plot _ (hs hy)}

theorem MetricPlot.of_le (h : MetricPlot j m U l g g₀ a) (hn : n ≤ m) :
    MetricPlot j n U l g g₀ a :=
  {h with plot := fun y hy => (h.plot y hy).of_le (Nat.cast_le.mpr hn)}

/-- Ordinary smooth plots. -/
structure MetricPath (j : Job) (m : ℕ) (U : Set (V 4)) (g₀ : E → Met) (a : E) : Prop where
  cd : ∀ y ∈ U, ContDiffAt ℝ m (fun h => g₀ h.1 h.2) (a,y)
  sliced : ∀ y ∈ U, ∀ᶠ h in 𝓝 (a,y), Sliced (g₀ h.1 h.2)
  periodic : ∀ᶠ x in 𝓝 a, Function.Periodic (g₀ x) (tx j.P 0)

theorem MetricPath.plot (h : MetricPath j m U g₀ a) (hm : 2 ≤ m) :
    MetricPlot j m U l (fun _ => g₀) g₀ a where
  plot y hy := plotAt_const (h.cd y hy) (by exact_mod_cast hm) (h.sliced y hy)
  periodic := h.periodic
  eventuallyPeriodic := tendsto_snd.eventually h.periodic

theorem MetricPath.mono (h : MetricPath j m U g₀ a) (hs : W ⊆ U) : MetricPath j m W g₀ a :=
  ⟨fun y hy => h.cd y (hs hy), fun y hy => h.sliced y (hs hy), h.periodic⟩

theorem MetricPath.of_le (h : MetricPath j m U g₀ a) (hn : n ≤ m) : MetricPath j n U g₀ a :=
  {h with cd := fun y hy => (h.cd y hy).of_le (Nat.cast_le.mpr hn)}

end

end

def KnobPath {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Job) (m : ℕ) (z : E → Knob → ℝ) (a : E) : Prop :=
  ∀ b ∈ j.keys, ContDiffAt ℝ m (fun x => z x b) a

namespace MarkAPI

variable {k : MarkKit} {j : Job} {U : Set (V 4)} {m : ℕ} [MarkAPI]

/-- Ordinary smooth execution (constant plot). For the `eval` projection
pass both tilt families the same and use `ContDiffAt.tendsCAt`. -/
theorem execute_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → Met} {z : E → Knob → ℝ} {u : Node → ℝ} {a : E}
    (hw : k.Works j m) (ha : k.Accepts j U (g a) (z a) u)
    (hg : MetricPath j (m + j.loss) (interior U) g a)
    (hz : KnobPath j m z a) :
    Execution k j m U (⊥ : Filter Unit)
      (fun _ => g) g (fun _ => z) z (fun _ => u) u a :=
  execute hw ha (hg.plot (by have := j.loss_bound; omega))
    (fun b hb => (hz b hb).tendsCAt) (fun n hn =>
      ⟨tendsto_const_nhds, .of_forall fun _ => (ha.valid.range n hn).1⟩)

/-- Get plots with a dummy parameter for convergence of the readings. -/
theorem execute_dummy {ι : Type} {l : Filter ι}
    {g : ι → Met} {g₀} {z : ι → Knob → ℝ} {z₀} {u : ι → Node → ℝ} {u₀}
    (hw : k.Works j m) (ha : k.Accepts j U g₀ z₀ u₀)
    (hg : TendsMetric j (m + j.loss) (interior U) l g g₀)
    (hz : TendsKnobs j l z z₀) (hu : TendsSlip j l u u₀) :
    Execution k j m U l
      (fun i _ => g i) (fun _ => g₀) (fun i _ => z i) (fun _ => z₀) u u₀ (0 : ℝ) :=
  execute hw ha (hg.dummy (by have := j.loss_bound; omega) _) (hz.dummy m _) hu

end MarkAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
