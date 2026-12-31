module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.ArmsSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore

/-!
# Terminal routes (§CK)

Internal interfaces for:

* strict programming of the terminal: `Paving`, the needed pieces
  in **slot** language;
* the deterministic routes from paving data, estimates
  in the nominal calculation, realization as `Arms`;
* nominal prediction.

## Paving

There are three runs of through operations and a reset.

1. `enter`. Clear hatch flag, remove packet in the static placement
   frame, apply a shear. We use a particularly simple version of the
   linear conjugator in CK.3: it suffices to add momentum depending
   on position. Linear response: feeding this momentum into
   the core yaw differential gives the desired slope to within a
   harmless bounded error.
2. Reset.
3. `exit`. Undo shear in the static frame.
4. `send`. Drain the momentum stacks. Apply the gateway to the
   terminal hole.

We describe runs in the orientation *hatch to hole*. Their strict paths
(`StrictPath`) are given and installed in forward-time order, i.e.,
reversed w.r.t. this orientation on the entrance. The placements on
each run use common offset coordinates; biases are *not* yet included.
We record endpoint identities also in terms of level-to-level `Arr`
at W, using `Lift.arr`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC Two Final CE Macro

def shearShape {d : ℕ} [NeZero d] (a : Fin d) : Shape d :=
  if a = 0 then .quad (.inl 0) else .mix (.inl 0) (.inl a)

/-- If `a` differs from 0, besides adding `m qₐ` to `p₀` we add `m q₀` to `pₐ`. -/
def shear {d : ℕ} [NeZero d] (a : Fin d) (m : ℝ) : Lift d ℂ :=
  (shearShape a).lift (-m : ℂ)

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
abbrev Row (D : Dim) := ℕ × Setting D

/-- Inputs to paving. -/
structure Kit (E : CB.Engine A) where
  k : Knobs
  S : Setup D
  l : Lab E
  p : Lab.Physical D l
  P : CC.Packet
  u : Row D → Side → Mask.State

namespace Kit

variable (t : Kit E)

abbrev ctx : Ctx (Row D) := Setting.ctx t.S t.k

structure Good : Prop where
  physical : ∃ M, t.p.Good t.S t.k M
  packet : t.P.Good t.k
  runs (out : Side) : Runs .nc t.ctx (fun i => t.u i out)

def priv (rom : ℕ) (i : Row D) : Priv D := ⟨i.1, rom, i.2⟩

def hatch (rom : ℕ) (i : Row D) (out : Side) : Arr D.d :=
  Tick.hatch t.l t.k t.P (priv rom i) out (t.u i out)

def ref (i : Row D) : Param := (t.l.j, i.2.mass t.k i.1)

end Kit

/-- Paving for both sides; compare `Arms` for the physical realization. -/
structure Paving (E : CB.Engine A) where
  rule : Rule D
  mag : ℕ → ℝ
  reset : Side → ResetPlan E
  coeff : Side → Row D → ℤ
  enter : Side → Row D → StrictPath E
  exit : Side → Row D → StrictPath E
  send : Side → Row D → StrictPath E

namespace Paving

variable (r : Paving E) (t : Kit E) (rom : ℕ) (out : Side) (i : Row D)

def P : Arr D.d :=
  (shear (i.2.head.axis out) (r.coeff out i)).arr (t.l.s i.1)

abbrev use (out : Side) : Use := .terminal out

def src : Arr D.d :=
  (r.reset out).src t.l t.k (use out) (Kit.priv rom i)

def dst : Arr D.d :=
  (r.reset out).dst t.l t.k (use out) (Kit.priv rom i)

def extra : Arr D.d :=
  (r.reset out).extra t.l t.k (use out) (Kit.priv rom i).job

def first (path : StrictPath E) : Arr D.d :=
  (bif out then path.start else path.stop).arr (t.l.s i.1)

def last (path : StrictPath E) : Arr D.d :=
  (bif out then path.stop else path.start).arr (t.l.s i.1)

/-- Strict placement at the seam. -/
def middle : Arr D.d :=
  first t out i (r.send out i)

/-- Placement at the hole: strict delivery. -/
def delivery : Arr D.d :=
  last t out i (r.send out i)

def wide (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (-0.91 * k.A)

def thin (n : ℕ) : ℝ := 1 / (100 * r.mag n)

/-- Delivery action. Zero K because this is a cotangent lift with
no change of level longitude. In fact K zero implies yaw zero here
(parameter-independent action). -/
structure Affine : Prop where
  K (x) : (r.delivery t out i).K x = 0
  map (x) :
    (r.delivery t out i).f x =
      let q := r.rule.full i.1 i.2 out + (r.mag i.1)⁻¹ • x.2.1
      (q + (E.score.origin (t.l.term out) - t.l.band out), (r.mag i.1) • x.2.2)

/-- Correct paths. `Bridge.Window` includes a length bound.
`loaded` makes all reset properties available in scope here. -/
structure Tiled : Prop where
  loaded : (r.reset out).Loaded t.k (use out) (Kit.priv rom i).job
  slope : |(r.coeff out i : ℝ) -
    scaleL i.1 ^ (0.019 * t.k.A) / t.l.s i.1 (t.ref i)| ≤ 2
  extra : r.extra t rom out i = drift t.l out i.1
    ((r.enter out i).len + (r.exit out i).len + (r.send out i).len)
  enter : Bridge.Window t.k i.1 (r.enter out i) (wide t.k i.1) (wide t.k i.1)
  exit : Bridge.Window t.k i.1 (r.exit out i) (wide t.k i.1) (wide t.k i.1)
  send : Bridge.Window t.k i.1 (r.send out i) (wide t.k i.1) (r.thin i.1)
  enter_start : first t out i (r.enter out i) = t.hatch rom i out
  enter_stop : last t out i (r.enter out i) = r.src t rom out i * r.P t out i
  exit_start : first t out i (r.exit out i) = r.dst t rom out i
  exit_stop : last t out i (r.exit out i) = r.middle t out i * (r.P t out i)⁻¹
  affine : r.Affine t out i
  enter_pos : 0 < (r.enter out i).len
  send_pos : 0 < (r.send out i).len

def rate (k : Knobs) : NC.Mode := .rate (k.lo 31000)

structure Easy : Prop where
  coeff : Runs .nc t.ctx (r.coeff out)
  enter : RunsPath (rate t.k) t.ctx (r.enter out)
  exit : RunsPath (rate t.k) t.ctx (r.exit out)
  send : RunsPath (rate t.k) t.ctx (r.send out)

structure Good : Prop where
  placement : PlaceSpec t.k (fun side _ => t.l.band side) r.rule
  mag : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
    r.mag n ∈ Set.Icc (B⁻¹ * scaleL n ^ (1.005 * t.k.A)) (B * scaleL n ^ (1.005 * t.k.A))
  scale {ι : Type} (C : Ctx ι) : RunsR .nc C (fun i => r.mag (C.n i))
  reset (side : Side) : (r.reset side).Spec t.S t.l t.k (use side)
  easy (side : Side) : r.Easy t side
  tiled (side : Side) : ∀ᶠ j in t.ctx.l, r.Tiled t rom side j

def Works : Prop :=
  ∃ ops : Job D → List (CB.Op A), Index .nc (Job.ctx D) ops ∧
    ∀ rom, Loads E t.k true ops rom → ∃ r : Paving E, r.Good t rom

def Contract : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
  A.bands = CD.alphabet → E.Spec →
    ∀ᶠ k in hierarchy, ∀ t : Kit E, t.k = k → t.Good → Works t

end Paving

/-!
## Nominal route

Each leg is compared in a single frame of offsets. We include
accumulated bias from all legs against the angular target in the
**steering** leg; to do this, choose the seam coordinates with an
extra bias. In fact, writing D[i] for through bias for run i
(enter, exit, send), the nominal steering endpoint (after exit),
relative to the strict middle placement, is

    P⁻¹ D[exit] (D[enter] D[exit] D[send])⁻¹ core (P D[enter])
    = D[send]⁻¹ P⁻¹ core P

since through bias is central. So in the placement including the
inverse through bias for the send run, this is just the conjugated
core.

We work throughout here in level coordinates; we convert the hatch
units (symmetric) when we do the physical realization.
-/

namespace Paving

variable (r : Paving E) (t : Kit E) (rom : ℕ) (c : Arm) (out : Side) (i : Row D)

/-! ### Routes

In the nominal calculation we concatenate trajectories in the chosen
offset frame on each leg.
-/

def run : Reset D (Lab.Tag E) := (r.reset out).run (Kit.priv rom i)

def H : Arr D.d := (r.P t out i)⁻¹ * (r.run rom out i).core * r.P t out i

def paid : Arr D.d := (drift t.l out i.1 (r.send out i).len)⁻¹

def seam : Arr D.d := r.middle t out i * r.paid t out i

def pre : Arr D.d := r.P t out i * drift t.l out i.1 (r.enter out i).len

def post : Arr D.d :=
  (drift t.l out i.1 ((r.enter out i).len + (r.exit out i).len + (r.send out i).len))⁻¹ *
    (r.run rom out i).core * r.pre t out i

def trail : Trail D.d (Lab.Tag E) :=
  let cv := Bridge.convert t.l out i.1
  match c with
  | .steer =>
    ((cv (r.enter out i)).append ((r.run rom out i).trail.right (r.pre t out i))).append
      ((cv (r.exit out i)).right (r.post t rom out i))
  | .deliver => (cv (r.send out i)).right (r.paid t out i)

def start : Arr D.d :=
  match c with
  | .steer => t.hatch rom i out
  | .deliver => r.seam t out i

def stop : Arr D.d :=
  match c with
  | .steer => r.seam t out i
  | .deliver => 1

def result : Arr D.d :=
  match c with
  | .steer => r.H t rom out i
  | .deliver => r.delivery t out i

/-- Price of an X-power with exponent e/10⁵, X=L^A. -/
def price (k : Knobs) (n : ℕ) (e : ℤ) : ℝ :=
  scaleL n ^ ((e / 100000 : ℝ) * k.A)

/-- Wider scales for momentum variations during steering. -/
def momentum : ℤ :=
  match c with
  | .steer => -96000
  | .deliver => -101000

/-- Center for momentum. Steering is calculated at zero.
Delivery may need a small center shift (on top of its
narrower scale for variations). -/
def Pivot (p : Rn D.d) : Prop :=
  match c with
  | .steer => p = 0
  | .deliver => r.mag i.1 * ‖p‖ ≤ scaleL i.1 ^ (-t.k.b / 3)

/-- Working chart (bounds at zero on radius 1).
Includes room for estimates on corrections. -/
def chart (p : Rn D.d) (x : Loc D.d) : Loc D.d :=
  let u := price t.k i.1 (-96000)
  (t.ref i + u • x.1, u • x.2.1, p + price t.k i.1 (momentum c) • x.2.2)

/-- Smaller chart for steering response. -/
def tight (x : Loc D.d) : Loc D.d :=
  (t.ref i + price t.k i.1 (-103880) • x.1, price t.k i.1 (-99800) • x.2)

def desired (x : Loc D.d) : ℝ :=
  i.2.turn t.k i.1 out + scaleL i.1 ^ (0.019 * t.k.A) * x.2.1 (i.2.head.axis out) +
    totalYaw (r.run rom out i).laps

/-- Ready for the physical perturbation calculus. -/
structure Route : Prop where
  start : (r.trail t rom c out i).start = r.start t rom c out i
  stop : (r.trail t rom c out i).stop = r.stop t c out i * r.result t rom c out i
  pos : 0 < (r.trail t rom c out i).len
  short : (r.trail t rom c out i).len ≤ scaleL i.1 ^ t.k.tiny
  control (p) (hp : r.Pivot t c i p) :
    (r.trail t rom c out i).On (t.l.track out i.1)
      (chart t c i p) 0 1 (price t.k i.1 10) (scaleL i.1 ^ (-10 : ℝ))
  result (p) (hp : r.Pivot t c i p) :
    Controlled (t.l.g i.1) (r.result t rom c out i)
      (chart t c i p) 0 1 (price t.k i.1 10)

structure Aimed : Prop where
  displacement : ABound 1 (fun x => (r.H t rom out i).f (tight t i x) - (tight t i x).2)
    0 (price t.k i.1 (-101850))
  angle : ABound 1 (fun x =>
    (r.H t rom out i).yaw (t.l.g i.1) (tight t i x) - r.desired t rom out i (tight t i x))
    0 (price t.k i.1 (-99300))

def Nominal : Prop :=
  ∀ side, ∀ᶠ j in t.ctx.l,
    (∀ leg, r.Route t rom leg side j) ∧ r.Aimed t rom side j

/-! ### Physical realization -/

/-- Ingress through the steering gauge conversion. -/
def source (x : D.WArgs) : D.Args :=
  let a := Arms.args i.1 x
  match c with
  | .steer =>
    (a.1, fullLift t.S.idx (unit D.d (t.l.s i.1) (t.k.h i.1)) (t.l.g i.1)
      (a.1, a.2.1, (t.k.h i.1)⁻¹ • a.2.2))
  | .deliver => a

/-- Physical flight through successive slots of a leg. -/
def chain (a : D.Args) : ℕ → D.Box
  | 0 => fullLift t.S.idx (r.trail t rom c out i).start (t.l.g i.1) a
  | j + 1 =>
    let tag := (r.trail t rom c out i).tag j
    (t.p.realize out tag i.1).F (a.1, chain a j)

def trace (a : D.Args) : D.Box :=
  let N := (r.trail t rom c out i).len
  fullLift t.S.idx (r.stop t c out i)⁻¹ (t.l.g i.1)
    (a.1, r.chain t rom c out i a N)

def go (x : D.WArgs) : D.Box := r.trace t rom c out i (source t c i x)

def slack (x : D.WArgs) : ℝ :=
  let loc := (Arms.args i.1 x).loc t.S.idx
  let ingress :=
    (unit D.d (t.l.s i.1) (t.k.h i.1)).yaw (t.l.g i.1)
      (loc.1, (t.k.h i.1)⁻¹ • loc.2)
  let toSeam := (r.H t rom out i).yaw (t.l.g i.1) loc
  ingress + toSeam - r.desired t rom out i (loc.1, pairsPC _ (r.go t rom .steer out i x).2)

def arms : Arms D where
  rule := r.rule
  mag := r.mag
  seam n s side x :=
    let a := Arms.args n x
    t.p.emb n (a.1, fullLift t.S.idx (r.seam t side (n, s)) (t.l.g n) a)
  go leg n s side := r.go t rom leg side (n, s)
  φ n s side := r.slack t rom side (n, s)

end Paving

/-!
## Nominal prediction contract

In a late-parameter context, given the setting free, the route is
at our disposal. We may make any prefix query in the operating
chart (e.g., during Picard correction).
-/

/-- All data for a paving ready for physical realization. -/
structure Stage (E : CB.Engine A) where
  t : Kit E
  rom : ℕ
  r : Paving E

namespace Stage

variable (w : Stage E) (c : Arm) (out : Side) (i : Row D)

abbrev k := w.t.k

structure Ready : Prop where
  strong : w.k.Strong
  engine : E.Spec
  kit : w.t.Good
  paving : w.r.Good w.t w.rom
  nominal : w.r.Nominal w.t w.rom

abbrev trail := w.r.trail w.t w.rom c out i
abbrev result := w.r.result w.t w.rom c out i
abbrev gauge := w.t.l.g i.1

abbrev valid : Prop := i.2.Good w.t.S w.k i.1

def On (x : Loc D.d) : Prop :=
  ∃ p z, w.r.Pivot w.t c i p ∧ ‖z‖ ≤ 1 / 2 ∧ x = Paving.chart w.t c i p z

end Stage

variable {κ α : Type}

/-- The nominal routes in a late context.
`outer`: data as late parameters vary. -/
structure Show (E : CB.Engine A) (S : Late κ α) where
  outer : κ → Stage E
  s : α → Setting D

namespace Show

variable {S : Late κ α} (X : Show E S) (c : Arm) (out : Side) (a : α)

abbrev stage := X.outer (S.proj a)
abbrev row : Row D := (S.n a, X.s a)
abbrev trail := (X.stage a).trail c out (X.row a)
abbrev result := (X.stage a).result c out (X.row a)
abbrev gauge := (X.stage a).gauge (X.row a)

structure Good : Prop where
  rate : S.rate = 1
  ready : ∀ᶠ k in S.outer, (X.outer k).Ready
  high : Tendsto (fun k => (X.outer k).k.hi 28500) S.outer atTop
  free : Free S X.s
  valid : ∀ᶠ i in S.l, (X.stage i).valid (X.row i)

def Inside (x : α → Loc D.d) : Prop :=
  ∀ᶠ i in S.l, (X.stage i).On c (X.row i) (x i)

structure Accessible : Prop where
  len : Free S (fun i => (X.trail c out i).len)
  tag {j} : Free S j → (∀ᶠ i in S.l, j i < (X.trail c out i).len) →
    Free S (fun i => (X.trail c out i).tag (j i))
  loc {j} : Free S j → (∀ᶠ i in S.l, j i ≤ (X.trail c out i).len) →
    ∀ {x}, Cheap S x → X.Inside c x →
      Cheap S (fun i => readout (X.gauge i) ((X.trail c out i).loc (j i)) (x i))
  result {x} : Cheap S x → X.Inside c x →
    Cheap S (fun i => readout (X.gauge i) (X.result c out i) (x i))

end Show

def Access : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
    {κ α : Type} {S : Late κ α} (X : Show E S),
    X.Good → ∀ c out, X.Accessible c out

namespace Show

variable {S : Late κ α} {X : Show E S}

lemma Good.valid_fiber (h : X.Good) :
    ∀ᶠ k in S.outer, ∀ᶠ i in S.fiber k, (X.outer k).valid (X.row i) := by
  filter_upwards [S.eventually_l.mp h.valid] with k hk
  filter_upwards [hk, S.proj_ok k] with i hi eq
  exact eq ▸ hi

lemma Good.tendsto_row (h : X.Good) :
    ∀ᶠ k in S.outer, Tendsto X.row (S.fiber k) (X.outer k).t.ctx.l := by
  filter_upwards [h.valid_fiber] with k e
  apply tendsto_inf.mpr
  exact ⟨tendsto_comap_iff.mpr (S.big k), tendsto_principal.mpr e⟩

lemma Good.eventually (h : X.Good) (P : Stage E → Row D → Prop)
    (e : ∀ w : Stage E, w.Ready → ∀ᶠ i in w.t.ctx.l, P w i) :
    ∀ᶠ i in S.l, P (X.stage i) (X.row i) := by
  apply S.eventually_l.mpr
  filter_upwards [h.ready, h.tendsto_row] with k hk ht
  filter_upwards [ht.eventually (e _ hk), S.proj_ok k] with i hi eq
  rwa [stage, eq]

open scoped Topology in
lemma Good.low (h : X.Good) :
    Tendsto (fun k => (X.outer k).k.lo 28500) S.outer (𝓝 0) := by
  simp only [Knobs.lo_eq_inv]
  exact tendsto_inv_atTop_zero.comp h.high

variable {β : Type} {T : Late κ β}

/-- Reindex words. -/
def pull (X : Show E S) (T : Late κ β) (p : β → α) : Show E T :=
  ⟨X.outer, X.s ∘ p⟩

lemma Good.pull (h : X.Good) {p : β → α} (e : S.Ext T p) : (X.pull T p).Good := by
  refine ⟨e.rate.symm.trans h.rate, h.ready.filter_mono e.outer, h.high.mono_left e.outer,
    h.free.lift e, ?_⟩
  filter_upwards [e.tendsto.eventually h.valid, e.proj] with i hi he
  rw [stage, row, ← he, ← e.n]
  exact hi

end Show
end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
