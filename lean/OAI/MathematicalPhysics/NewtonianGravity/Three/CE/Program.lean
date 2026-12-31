module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Calls
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Expand
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound

/-!
# The calibration program and the nominal trail of a row (§CE)

Use four-strip rows; the outer pair performs linear calibrations,
the inner pair routes to/from the raw call. Combine to get a
through path between seat and dock on each side of each call.
Strict paths work in physical-forward order on both sides.

* `Program`: both the publicly indexed list of token operations
  and the privately predictable strict paths, which achieve the
  placements when the deck is loaded.
* Convert both sides to nominal trails in tracing order
  (`pre` / `post`) and link up to get an entire `rowPath`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

open Filter Metric NC Two Final
open scoped FastNormed FastCore

variable {D : Dim} (x : Scene D)

@[expose] public section

abbrev lane := x.u.lane
abbrev seat0 (p : Priv D) (off : ℕ) := seat x.E x.k p x.lane off 0

/-- Physical base address of row. -/
abbrev base (j : PubIndex D) := Layout.base x.k j.1.n x.u j.2

/-- Through rectangle. -/
abbrev breadth (p : Priv D) := P p (-0.9021 * x.k.A)
abbrev rect (p : Priv D) : Set (Pairs D.d ℂ) :=
  Bridge.rect (x.breadth p) (x.breadth p)

structure SidePaths (y : PrivIndex D) (l r : Macro.StrictPath x.E) : Prop where
  left : l.On (x.rect y.1) (x.halfLen y.1.n)
    (x.seat0 y.1 (x.base (drop y)))
    (x.dock y true)
  right : r.On (x.rect y.1) (x.halfLen y.1.n)
    (x.dock y false)
    (x.seat0 y.1 (x.base (drop y) + Layout.block x.k y.1.n))

abbrev Tokens := List (CB.Op x.A)

def LoadedFor (ops : Job D → x.Tokens) (p : Priv D) : Prop :=
  Macro.Deck x.E (p.job.boot x.k) x.lane (x.u.off x.k p.n) (ops p.job)

abbrev LoadedCtx (ops : Job D → x.Tokens) := x.J.on {y | x.LoadedFor ops y.1}

/-- Scheduled reset. Paths in physical-forward order, on left (true)
and right (false) sides of each call, certified assuming the deck condition. -/
structure Program where
  ops : Job D → x.Tokens
  index : Index .nc (Job.ctx D) ops
  size : ∀ᶠ j in (Job.ctx D).l, (ops j).length = Layout.amount x.k j.n
  path : Bool → PrivIndex D → Macro.StrictPath x.E
  works : ∀ᶠ y in (x.LoadedCtx ops).l, x.SidePaths y (path true y) (path false y)
  runs : ∀ side, Macro.RunsPath (middle x.k) (x.LoadedCtx ops) (path side)

theorem rect_norm {p : Priv D} {z} (hz : z ∈ x.rect p) : ‖z‖ ≤ x.breadth p := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact Sum.rec hz.1 hz.2

theorem low_middle : Below (low x.k) (middle x.k) := by
  unfold low middle; rw [Below]; cost

end

/-! ## Obtaining the four strips -/

abbrev pub := x.loop.pub D

abbrev wide (j : PubIndex D) := x.k.stripLen j.1.n

abbrev domain (p : Priv D) : Set (Pairs D.d ℂ) :=
  closedBall 0 (P p (-0.902 * x.k.A))

abbrev loaded (off : PubIndex D → ℕ) (ops : PubIndex D → x.Tokens) : Set (PrivIndex D) :=
  {y | Macro.Deck x.E (y.1.job.boot x.k) x.lane (off (drop y)) (ops (drop y))}

/-- One strip with paths. -/
structure Strip (off : PubIndex D → ℕ) (left right : PrivIndex D → Lift D.d ℂ) where
  ops : PubIndex D → x.Tokens
  index : Index .nc x.pub ops
  size : ∀ᶠ j in x.pub.l, (ops j).length = x.wide j

  path : PrivIndex D → Macro.StrictPath x.E
  runs : Macro.RunsPath (middle x.k) (x.J.on (x.loaded off ops)) path
  works : ∀ᶠ y in (x.J.on (x.loaded off ops)).l,
    (path y).On (x.domain y.1) (x.wide (drop y) * x.time y.1.n) (left y) (right y)

theorem has_strip {off left right}
    (h : HasStrip x.E x.k x.S x.loop x.lane off left right) :
    Nonempty (x.Strip off left right) := by
  obtain ⟨ops, index, size, path, runs, works⟩ := h
  exact ⟨ops, index, size, path, runs, works⟩

abbrev offB (j) := x.base j + x.wide j
abbrev offC (j) := x.offB j + x.wide j
abbrev offD (j) := x.offB j + 2 * x.wide j
abbrev endD (j) := x.offD j + x.wide j

abbrev seat0At (off : PubIndex D → ℕ) (y : PrivIndex D) := x.seat0 y.1 (off (drop y))

def calLift (s) (y : PrivIndex D) := Lift.linear (complexify (x.matrixQ y s))

abbrev atPort (s) (y : PrivIndex D) := placeAt (x.rounded y s)

/-- Four strips: linear strip and gateway strip; gateway strip and linear strip.
Call between gateway strips. -/
structure Strips where
  a : x.Strip x.base (x.seat0At x.base)
    (fun y => x.seat0At x.offB y * x.calLift true y)
  b : x.Strip x.offB (x.seat0At x.offB) (x.atPort true)
  c : x.Strip x.offC (x.atPort false) (x.seat0At x.offD)
  d : x.Strip x.offD (fun y => x.seat0At x.offD y * x.calLift false y)
    (x.seat0At x.endD)

theorem has_strips : Nonempty x.Strips := by
  obtain ⟨b, c⟩ := x.placements.strips _ x.runs_chip
    (x.row.mono fun y h => h.dial.chip y.2)
  have idx := (x.loop.runs_pub D).snd
  have base : Runs .nc x.pub x.base :=
    Layout.runs_base _ _ Runs.n IsPoly.self idx
  have tail : Runs .nc x.pub x.offD :=
    Layout.runs_tailPC _ _ Runs.n IsPoly.self idx
  have lin (s) (off) (h : Runs .nc x.pub off) := x.linear _ x.loop x.lane s _ _
    h (x.calCode s).runs ((x.calCode s).close.mono fun _ h => h.digit)
  have a := lin true _ base
  have d := lin false _ tail
  simp only [x.action] at a d
  exact ⟨(x.has_strip a).some, (x.has_strip b).some, (x.has_strip c).some,
    (x.has_strip d).some⟩

namespace Strips

variable {x} (s : x.Strips)

/-! ## Token order and addressing -/

def rowOps (j) := s.a.ops j ++ (s.b.ops j ++ (s.c.ops j ++ s.d.ops j))

theorem index_rowOps : Index .nc x.pub s.rowOps :=
  s.a.index.append (s.b.index.append (s.c.index.append s.d.index))

theorem size_rowOps :
    ∀ᶠ j in x.pub.l, (s.rowOps j).length = Layout.block x.k j.1.n := by
  filter_upwards [s.a.size, s.b.size, s.c.size, s.d.size] with j a b c d
  simp only [rowOps, List.length_append, a, b, c, d, wide, Layout.block]; omega

/-- One row in physical order. -/
def block (j : Job D) (i) := s.rowOps (j, Layout.flip x.k j.n x.u i)

def ops (j : Job D) := (List.range (x.count j.n)).flatMap (s.block j)

theorem uniform :
    ∀ᶠ j in (Job.ctx D).l, UniformBlocks (List.range (x.count j.n))
      (s.block j) (Layout.block x.k j.n) :=
  (Loop.eventually_pub.mp s.size_rowOps).mono fun _ h _ hi =>
    h _ (Layout.flip_lt _ (List.mem_range.mp hi))

theorem size :
    ∀ᶠ j in (Job.ctx D).l, (s.ops j).length = Layout.amount x.k j.n := by
  filter_upwards [s.uniform] with j h
  rw [ops, h.length, List.length_range]; rfl

theorem index : Index .nc (Job.ctx D) s.ops := by
  have r : Runs .nc (Job.ctx D) Job.n := Runs.n
  have b : (Job.ctx D).Poly Job.n := IsPoly.self
  refine (Index.range (m := .nc) (Layout.runs_count x.k r b)).flatMap
    (Layout.runs_block _ r b) s.uniform ?_
  intro α C j e i ri hi
  refine s.index_rowOps.lift (Loop.of_pub e
    (Layout.runs_flip _ _ (r.lift e) ?_ ri)
    (Eventually.of_forall fun a => Layout.flip_lt _ (List.mem_range.mp (hi a))))
  nc [e]

/-! ## Loaded deck -/

abbrev ctx := x.LoadedCtx s.ops

theorem extJ : Ext x.J s.ctx id := Ext.on _ _

theorem row : ∀ᶠ y in s.ctx.l, x.Row y :=
  s.extJ.tendsto.eventually x.row

/-- Deck condition for a row subprogram, from that of the reset program. -/
theorem deck :
    ∀ᶠ y in s.ctx.l, y ∈ x.loaded x.base s.rowOps := by
  have job := (Priv.ext_job x.S x.k).trans (x.extW.trans s.extJ)
  have load : ∀ᶠ y in s.ctx.l, x.LoadedFor s.ops y.1 := x.J.mem_on
  filter_upwards [s.row, load, job.tendsto.eventually s.uniform] with y h deck u
  change Macro.Deck x.E _ x.lane _ (s.ops y.1.job) at deck
  change UniformBlocks (List.range (x.count y.1.n)) (s.block y.1.job) _ at u
  have d := deck.flatMap u (Layout.flip x.k y.1.n x.u y.2)
    (by rw [List.length_range]; exact Layout.flip_lt _ h.index)
  rw [List.getElem_range, block, show y.1.job.n = y.1.n from rfl, Layout.flip_flip _ h.index] at d
  exact d

theorem split :
    ∀ᶠ y in s.ctx.l, y ∈ x.loaded x.base s.a.ops ∧ y ∈ x.loaded x.offB s.b.ops ∧
      y ∈ x.loaded x.offC s.c.ops ∧ y ∈ x.loaded x.offD s.d.ops := by
  have e := ((x.loop.ext_drop x.S x.k).trans s.extJ).tendsto
  change Tendsto drop s.ctx.l x.pub.l at e
  filter_upwards [s.deck, e.eventually s.a.size, e.eventually s.b.size, e.eventually s.c.size]
    with y h a b c
  change Macro.Deck _ _ _ _ (s.rowOps _) at h
  unfold rowOps at h
  have bcd := h.right
  rw [a] at bcd
  have cd := bcd.right
  rw [b] at cd
  refine ⟨h.left, bcd.left, cd.left, ?_⟩
  have d := cd.right
  rw [c, Nat.add_assoc (_ + _), ← two_mul] at d
  exact d

/-! ## Combining the paths -/

/-- Both sides: linear calibration built into the gateway. -/
def path : Bool → PrivIndex D → Macro.StrictPath x.E
  | true, y => (s.a.path y).append ((s.b.path y).right (x.calLift true y))
  | false, y => ((s.c.path y).right (x.calLift false y)).append (s.d.path y)

abbrev Sub (off) (ops) :=
  Ext (x.J.on (x.loaded off ops)) s.ctx id

theorem subs : s.Sub x.base s.a.ops ∧ s.Sub x.offB s.b.ops ∧
    s.Sub x.offC s.c.ops ∧ s.Sub x.offD s.d.ops :=
  ⟨s.extJ.of_on (s.split.mono fun _ h => h.1),
    s.extJ.of_on (s.split.mono fun _ h => h.2.1),
    s.extJ.of_on (s.split.mono fun _ h => h.2.2.1),
    s.extJ.of_on (s.split.mono fun _ h => h.2.2.2)⟩

theorem runs (side) : Macro.RunsPath (middle x.k) s.ctx (s.path side) := by
  have r (b) : RunsLift (middle x.k) s.ctx (x.calLift b) :=
    ((RunsLift.linear (x.runs_matrixQ b).ofReal).mono x.low_middle).lift s.extJ
  obtain ⟨a, b, c, d⟩ := s.subs
  cases side
  · exact ((s.c.runs.lift c).right (r _)).append (s.d.runs.lift d)
  · exact (s.a.runs.lift a).append ((s.b.runs.lift b).right (r _))

theorem maps {y} (h : x.Row y) (b) :
    Set.MapsTo (x.calLift b y).f (x.rect y.1) (x.domain y.1) := by
  intro z hz
  apply mem_closedBall_zero_iff.mpr
  let A := (complexify (x.matrixQ y b)).clm
  refine (A.le_of_opNorm_le (h.matrixQ b).complex z).trans ?_
  power_bound h.hb [x.rect_norm hz]; cost

theorem works :
    ∀ᶠ y in s.ctx.l, x.SidePaths y (s.path true y) (s.path false y) := by
  obtain ⟨a, b, c, d⟩ := s.subs
  filter_upwards [s.row, a.tendsto.eventually s.a.works, b.tendsto.eventually s.b.works,
    c.tendsto.eventually s.c.works, d.tendsto.eventually s.d.works] with y h ha hb hc hd
  have sub : x.rect y.1 ⊆ x.domain y.1 := fun _ hz =>
    mem_closedBall_zero_iff.mpr ((x.rect_norm hz).trans (by power_bound h.hb; cost))
  dsimp only [id_eq] at ha hb hc hd
  constructor
  · rw [halfLen, two_mul]
    exact (ha.mono sub).append (hb.right _ (maps h true))
  · have e : x.base (drop y) + Layout.block x.k y.1.n = x.endD (drop y) := by
      change _ + 4 * x.wide (drop y) = _
      unfold endD offD offB
      omega
    rw [halfLen, two_mul, e]
    exact (hc.right _ (maps h false)).append (hd.mono sub)

end Strips

theorem has_program : Nonempty x.Program := by
  obtain ⟨s⟩ := x.has_strips
  exact ⟨s.ops, s.index, s.size, s.path, s.works, s.runs⟩

public def program : x.Program := Classical.choice x.has_program

/-! ## The deck condition and contexts -/

@[expose] public section

abbrev ops := x.program.ops
abbrev Loaded := x.LoadedFor x.ops
/-- `W` with deck condition. -/
abbrev K := x.W.on {p | x.Loaded p}
/-- `J` with deck condition. -/
abbrev R := x.LoadedCtx x.ops

theorem extK : Ext x.W x.K id := Ext.on _ _
theorem extR : Ext x.J x.R id := Ext.on _ _

theorem toRow {α : Type} {C : Ctx α} {p}
    (e : Ext x.K C p) {i} (ri : Runs .nc C i)
    (hi : ∀ᶠ z in C.l, i z < x.count (p z).n) :
    Ext x.R C (fun z => (p z, i z)) :=
  (Loop.of_priv (x.extK.trans e) ri hi).of_on (e.tendsto.eventually x.W.mem_on)

/-- Row readiness for the through paths (after using the deck condition). -/
structure Working (y : PrivIndex D) : Prop extends x.Row y where
  paths : x.SidePaths y (x.program.path true y) (x.program.path false y)

/-- Readiness at the level of a reset. -/
structure Active (p : Priv D) : Prop extends x.Ready p where
  size : (x.ops p.job).length = Layout.amount x.k p.n
  working (i) : i < x.count p.n → x.Working (p, i)

theorem working : ∀ᶠ y in x.R.l, x.Working y :=
  ((x.extR.tendsto.eventually x.row).and x.program.works).mono fun _ h => ⟨h.1, h.2⟩

theorem active : ∀ᶠ p in x.K.l, x.Active p := by
  apply x.W.eventually_on.mpr
  filter_upwards [x.ready, (Priv.ext_job x.S x.k).tendsto.eventually x.program.size,
    Loop.eventually_priv.mp (x.J.eventually_on.mp x.working)]
  exact fun _ h l w load => ⟨h, l, fun i hi => w i hi load⟩

/-! ## The nominal through paths -/

abbrev Path := Trail D.d (Lab.Tag x.E)

/-- Through path with drift. -/
def side (y : PrivIndex D) (b : Bool) : x.Path :=
  Bridge.convert x.l x.fwd y.1.n (x.program.path b y)

abbrev pre (y) := x.side y x.fwd
abbrev post (y) := x.side y (!x.fwd)

/-- Arrow at a row cut. -/
def seatArrow (p : Priv D) (i : ℕ) :=
  (x.seat0 p (Layout.cut x.k p.n x.u i)).arr (x.l.s p.n)

/-- Bias for through slots. -/
abbrev slip (p : Priv D) := drift x.l x.fwd p.n
abbrev half (p : Priv D) := x.slip p (x.halfLen p.n)

abbrev sideRad (p : Priv D) := P p (-0.9025 * x.k.A)

/-- Step defect. -/
abbrev tol (p : Priv D) := P p (-x.k.hi 29460)

namespace Working
variable {x} {y : PrivIndex D} (h : x.Working y)
include h

theorem length (b) : (x.program.path b y).len = x.halfLen y.1.n := by
  cases b
  · exact h.paths.right.length
  · exact h.paths.left.length

theorem side_len (b) : (x.side y b).len = x.halfLen y.1.n := h.length b

theorem window (b) :
    Bridge.Window x.k y.1.n (x.program.path b y) (x.breadth y.1) (x.breadth y.1) := by
  constructor
  · rw [h.length]; exact h.toHere.halfLen.trans (by power_bound h.hb; cost)
  · rw [h.length]
    cases b
    · rw [h.paths.right.start, h.paths.right.stop]; exact h.paths.right
    · rw [h.paths.left.start, h.paths.left.stop]; exact h.paths.left
  · have anchor (j) :
        Bridge.Anchor x.k y.1.n (x.breadth y.1) (x.breadth y.1) (x.seat0 y.1 j) := by
      have seat := h.seats.seat y.1 rfl x.lane j 0
      exact ⟨seat.good, fun z hz => (seat.cot z).trans
        ((x.rect_norm hz).trans (by power_bound h.hb; cost))⟩
    cases b
    · right; rw [h.paths.right.stop]; exact anchor _
    · left; rw [h.paths.left.start]; exact anchor _

theorem side (b) :
    (x.side y b).On (x.track y.1) id (x.origin y.1) (x.sideRad y.1)
      (x.b y.1 30300) (x.tol y.1) := by
  have g := h.bridge _ x.fwd (h.window b) id (x.origin y.1) (x.breadth y.1)
    (by positivity)
    (h.toHere.parameter (by power_bound h.hb; cost))
    (x.ab_snd _).fst (x.ab_snd _).snd
  refine (g.shrink ?_).mono le_rfl ?_
  · power_bound h.hb [] [h.δ]
    cost
  · power_bound h.hb; cost

theorem pre_start : (x.pre y).start = x.seatArrow y.1 y.2 := by
  rw [pre, Scene.side, Bridge.convert_start, seatArrow,
    (Layout.cut_eq _ h.index).1]
  unfold fwd
  cases x.u.fwd
  · rw [Bool.cond_false, h.paths.right.stop]; rfl
  · rw [Bool.cond_true, h.paths.left.start]; rfl

theorem post_start : (x.post y).start = x.dockMap y (!x.fwd) := by
  rw [post, Scene.side, Bridge.convert_start]
  cases x.fwd
  · rw [Bool.cond_false, Bool.not_false, h.paths.left.stop]; rfl
  · rw [Bool.cond_true, Bool.not_true, h.paths.right.start]; rfl

theorem pre_stop : (x.pre y).stop = x.dockMap y x.fwd * x.half y.1 := by
  rw [pre, Scene.side, Bridge.convert_stop, h.length]
  refine (drift_commute ..).eq.trans (congrArg (· * x.half y.1) ?_)
  cases x.fwd
  · rw [Bool.cond_false, h.paths.right.start]; rfl
  · rw [Bool.cond_true, h.paths.left.stop]; rfl

theorem post_stop : (x.post y).stop = x.seatArrow y.1 (y.2 + 1) * x.half y.1 := by
  rw [post, Scene.side, Bridge.convert_stop, h.length]
  refine (drift_commute ..).eq.trans (congrArg (· * x.half y.1) ?_)
  rw [seatArrow, (Layout.cut_eq _ h.index).2]
  unfold fwd
  cases x.u.fwd
  · rw [Bool.cond_false, Bool.not_false, h.paths.left.start]; rfl
  · rw [Bool.cond_true, Bool.not_true, h.paths.right.stop]; rfl

end Working

/-! ## Access -/

variable {α : Type} {ctx : Ctx α}

theorem tends {p} (e : Ext x.W ctx p) : Tendsto ctx.n ctx.l atTop :=
  ((Priv.tendsto x.S x.k).comp e.tendsto).congr e.n

theorem toW {y} (e : Ext x.R ctx y) : Ext x.W ctx (fun a => (y a).1) :=
  x.extW.trans (x.extR.trans e)

theorem access_slip {p} (e : Ext x.W ctx p)
    {i} (ri : Runs .nc ctx i)
    {z} (rz : RunsR (middle x.k) ctx z)
    (hz : ∀ᶠ a in ctx.l, dist (z a).1 x.l.ref ≤ x.l.rad / 2) :
    RunsR (middle x.k) ctx
      (fun a => readout (x.g (p a)) (x.slip (p a) (i a)) (z a)) :=
  (runs_drift x.good (x.tends e) x.fwd ri.up rz hz).congr
    (Eventually.of_forall fun a => by dsimp only; rw [← e.n]; rfl)

variable {y : α → PrivIndex D} (e : Ext x.R ctx y) (b : Bool)
    {i} (ri : Runs .nc ctx (i : α → ℕ))
include e ri

theorem access_side_tag (hi : ∀ᶠ a in ctx.l, i a < (x.side (y a) b).len) :
    Runs (middle x.k) ctx (fun a => (x.side (y a) b).tag (i a)) :=
  Bridge.access_tag x.l x.fwd ((x.program.runs b).lift e) ri hi

theorem access_side (hi : ∀ᶠ a in ctx.l, i a ≤ (x.side (y a) b).len)
    {z} (rz : RunsR (middle x.k) ctx z)
    (hz : ∀ᶠ a in ctx.l, dist (z a).1 x.l.ref ≤ x.l.rad / 2) :
    RunsR (middle x.k) ctx
      (fun a => readout (x.g (y a).1) ((x.side (y a) b).loc (i a)) (z a)) := by
  refine (Bridge.access x.spec x.good x.fwd (x.tends (x.toW e)) ((x.program.runs b).lift e)
    ri rz ?_).congr (Eventually.of_forall fun a => by dsimp only; rw [← e.n]; rfl)
  filter_upwards [e.tendsto.eventually x.working, hi, hz] with a h i z
  rw [← e.n]
  exact ⟨i, z, _, _, h.window b⟩

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

/-!
## The nominal trail of a row

Use the call summary to set up the second half of the path
(`post`), changing its frame also to account for the bias of
the first half. Between the two halves we insert the raw call,
checking the *defect* (against the installed comparison map)
across that slot.

We work in tracing order and can then treat all rows alike.
-/

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

open Filter Metric NC Two Final
open scoped FastNormed FastCore

/-! ### Joining across one slot -/

namespace Trail
variable {d : ℕ} {T : Type} (p q : Trail d T) (t : T)

/-- Insert a slot between two trails. -/
def link : Trail d T where
  len := p.len + 1 + q.len
  tag i := if i < p.len then p.tag i else
    if i = p.len then t else q.tag (i - (p.len + 1))
  loc i := if i ≤ p.len then p.loc i else q.loc (i - (p.len + 1))

theorem link_len : (link p q t).len = p.len + 1 + q.len := rfl

theorem link_start : (link p q t).start = p.start := by
  dsimp only [start, link]
  rw [ite_eq_left (Nat.zero_le _)]

theorem link_stop : (link p q t).stop = q.stop := by
  dsimp only [stop, link]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

variable {p q t}
  {S : Track d T} {x : Loc d} {r B ε : ℝ}

theorem On.link (hp : p.On S id x r B ε) (hq : q.On S id x r B ε)
    (step : S.Step id x r ε t p.stop q.start) :
    (link p q t).On S id x r B ε where
  control i hi := by
    rw [link_len] at hi
    dsimp only [Trail.link]
    split
    · exact hp.control i ‹_›
    · exact hq.control _ (by omega)
  step i hi := by
    rw [link_len] at hi
    dsimp only [Trail.link]
    rcases lt_trichotomy i p.len with h | rfl | h
    · rw [ite_eq_left h, ite_eq_left h.le, ite_eq_left (show _ ≤ _ from h)]
      exact hp.step i h
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left le_rfl, ite_eq_right (by omega),
      Nat.sub_self]
      exact step
    · rw [ite_eq_right h.not_gt, ite_eq_right h.ne', ite_eq_right h.not_ge, ite_eq_right (by omega),
      Nat.succ_sub h]
      exact hq.step _ (by omega)

/-- Change of frame at identity chart. -/
theorem On.right_base (hp : p.On S id x r B ε)
    {A} {s b u : ℝ} (ha : Controlled S.gauge A id x s b)
    (hf : ABound s (fun z => A.eval z - x) x u) (hu : u < r) :
    (p.right A).On S id x s (B + b) ε :=
  On.right (hp.comp hf hu) ha

end Trail

namespace Scene

variable {D : Dim} (x : Scene D)

/-! ### Bias insertion -/

theorem slip_eval (p i) : (x.slip p i).eval = id := funext fun _ => drift_eval ..

theorem slip_comm (p i a) : x.slip p i * a = a * x.slip p i :=
  (drift_commute ..).eq

namespace Here
variable {x} {p : Priv D} (h : x.Here p)
include h

theorem slip {i : ℕ} (hi : (i : ℝ) ≤ x.b p 31800)
    {r} (small : r ≤ x.r p 40000) :
    Controlled (x.g p) (x.slip p i) id (x.origin p) r (x.b p 31500) := by
  refine (h.calm.drift_control (h.parameter small) (x.ab_snd _) _ _).mono (max_le ?_ ?_)
  · exact small.trans (by power_bound h.hb; cost)
  · power_bound h.hb [hi]
    · positivity
    · cost

theorem slip_right {i : ℕ} (hi : (i : ℝ) ≤ x.b p 31800)
    {r} (small : r ≤ x.r p 40000) {A B}
    (ha : Controlled (x.g p) A id (x.origin p) r B) :
    Controlled (x.g p) (A * x.slip p i) id (x.origin p) r (B + x.b p 31500) := by
  refine Controlled.mul ?_ (h.slip hi small)
  rw [slip_eval]
  exact ha

end Here

/-! ### Row trail -/

abbrev rowRad (p : Priv D) := P p (-0.903 * x.k.A)

/-- Frame change for the second half. -/
def shift (y) := x.call y * x.half y.1

abbrev finish (y) := (x.post y).right (x.shift y)

/-- Trail in tracing order, both halves linked across raw slot.
See `Working.row_start`, `row_stop`, `row_on`. -/
def rowPath (y : PrivIndex D) : x.Path :=
  Trail.link (x.pre y) (x.finish y) (.inr (x.who y.2))

namespace Working
variable {x} {y : PrivIndex D} (h : x.Working y)
include h

theorem row_len : (x.rowPath y).len = x.stride y.1.n := by
  rw [rowPath, Trail.link_len, finish, Trail.right_len, pre, post,
    h.side_len, h.side_len, add_right_comm]
  rfl

theorem row_start : (x.rowPath y).start = x.seatArrow y.1 y.2 := by
  rw [rowPath, Trail.link_start, h.pre_start]

theorem row_stop :
    (x.rowPath y).stop =
      x.seatArrow y.1 (y.2 + 1) * (x.call y * x.slip y.1 (x.both y.1.n)) := by
  rw [rowPath, Trail.link_stop, finish, Trail.right_stop, h.post_stop, shift, mul_assoc,
    ← mul_assoc (x.half y.1), half, slip_comm, mul_assoc,
    slip, ← drift_add]
  rfl

theorem special (i) :
    (x.rowPath y).tag i = Lab.special x.E ↔
    i = x.halfLen y.1.n ∧ x.u = .tick ∧ y.2 = 3 := by
  rw [← h.side_len x.fwd]
  dsimp only [rowPath, Trail.link, Lab.special, pre]
  split
  · rename_i hi
    exact iff_of_false (by intro e; cases e) (fun h => hi.ne h.1)
  split
  · rename_i hi
    rw [Sum.inr.injEq, who, Layout.who_long, and_iff_right hi]
  · rename_i hi
    exact iff_of_false (by intro e; cases e) (fun h => hi h.1)

theorem at_raw :
    (x.rowPath y).loc (x.halfLen y.1.n) = x.dockMap y x.fwd * x.half y.1 := by
  rw [← h.pre_stop, ← h.side_len x.fwd]
  dsimp only [rowPath, Trail.link, pre, Trail.stop]
  rw [ite_eq_left le_rfl]

private theorem wide : x.rowRad y.1 ≤ x.r y.1 30208 := by
  power_bound h.hb; cost

private theorem call_small : x.rowRad y.1 ≤ x.r y.1 30210 := by
  power_bound h.hb; cost

private theorem small : x.rowRad y.1 ≤ x.r y.1 40000 := by
  power_bound h.hb; cost

private theorem seam :
    (x.track y.1).Step id (x.origin y.1) (x.rowRad y.1) (x.tol y.1)
      (.inr (x.who y.2)) (x.pre y).stop (x.finish y).start := by
  rw [h.pre_stop, finish, Trail.right_start, h.post_start, shift, ← mul_assoc, half]
  refine Track.Step.right ?_ ?_ ?_ (h.toHere.slip h.toHere.halfLen h.small).regular
  · rw [slip_eval]
    exact h.toRow.defect.shrink h.wide
  · rw [slip_eval]
    exact fun _ hz => h.toRow.start_reg (ball_subset_ball h.wide hz)
  · rw [slip_eval]
    exact fun _ hz => h.toRow.stop_reg (ball_subset_ball h.wide hz)

private theorem shift_control :
    Controlled (x.g y.1) (x.shift y) id (x.origin y.1)
      (x.rowRad y.1) (x.b y.1 30209) := by
  refine (h.toHere.slip_right h.toHere.halfLen h.small
    (h.toRow.call_control.shrink h.call_small)).mono ?_
  power_bound h.hb; cost

private theorem shift_shift :
    ABound (x.rowRad y.1) (fun z => (x.shift y).eval z - x.origin y.1)
      (x.origin y.1) (P y.1 (-0.9029 * x.k.A)) := by
  have e : (x.shift y).eval = (x.call y).eval := by
    ext z : 1; rw [shift, Arr.eval_mul, half, slip_eval]; rfl
  rw [e]
  refine (h.toRow.call_control.movement h.toRow.call_center h.call_small).mono ?_
  power_bound h.hb; cost

private theorem short : P y.1 (-0.9029 * x.k.A) < x.sideRad y.1 := by
  power_bound h.hb; cost

theorem row_on :
    (x.rowPath y).On (x.track y.1) id (x.origin y.1)
      (x.rowRad y.1) (x.b y.1 30170) (x.tol y.1) := by
  refine Trail.On.link ?_ ?_ h.seam
  · refine ((h.side _).shrink ?_).mono ?_ le_rfl
    · power_bound h.hb; cost
    · power_bound h.hb; cost
  · refine ((h.side _).right_base h.shift_control h.shift_shift h.short).mono ?_ le_rfl
    power_bound h.hb; cost

end Working

/-! ### Access to a row -/

abbrev RowBall (y : PrivIndex D) := ball (x.origin y.1) (x.rowRad y.1)

namespace Working
variable {x} {y : PrivIndex D} (h : x.Working y) {z} (hz : z ∈ x.RowBall y)
include h hz

private theorem inner : dist z.1 x.l.ref ≤ x.l.rad / 2 :=
  h.toHere.inner_param h.small hz

private theorem shift_into :
    (x.shift y).eval z ∈ ball (x.origin y.1) (x.sideRad y.1) :=
  image_ball h.shift_shift h.short hz

private theorem shift_reg : (x.shift y).Reg (x.g y.1) (x.g y.1) z :=
  h.shift_control.regular _ hz

private theorem post_reg {i} (hi : i ≤ (x.post y).len) :
    ((x.post y).loc i).Reg (x.g y.1) (x.g y.1) ((x.shift y).eval z) :=
  ((h.side (!x.fwd)).control _ hi).regular _ (h.shift_into hz)

end Working

variable {α : Type} {ctx : Ctx α} {y : α → PrivIndex D} (e : Ext x.R ctx y)
include e

private theorem runs_len (b) :
    Runs .nc ctx (fun a => (x.side (y a) b).len) :=
  (x.program.runs b).len.lift e

theorem access_row_tag {i} (ri : Runs .nc ctx i)
    (hi : ∀ᶠ a in ctx.l, i a < (x.rowPath (y a)).len) :
    Runs (middle x.k) ctx (fun a => (x.rowPath (y a)).tag (i a)) := by
  have len : Runs .nc ctx (fun a => (x.pre (y a)).len) := x.runs_len e _
  have raw := x.runs_who.lift (x.extR.trans e)
  dsimp only [rowPath, Trail.link]
  refine Runs.ite_on (ri.lt len).up
    (x.access_side_tag (e.trans (Ext.on ctx _)) _ (ri.on _) ctx.mem_on) ?_
  refine Runs.ite_on ((ri.eq len).on _).up (((raw.on _).on _).up.inr) ?_
  refine x.access_side_tag ((e.trans (Ext.on ctx _)).trans (Ext.on _ _)) (!x.fwd)
    (((ri.sub (len.add (.const 1))).on _).on _) ?_
  refine Ctx.eventually_on _ |>.mpr (ctx.eventually_on.mpr ?_)
  refine hi.mono fun a h n e => ?_
  change ¬ i a < (x.pre (y a)).len at n
  change ¬ i a = (x.pre (y a)).len at e
  rw [rowPath, Trail.link_len, finish, Trail.right_len] at h
  change _ < (x.post (y a)).len
  omega

variable {z : α → Loc D.d} (rz : RunsR (middle x.k) ctx z)
    (hz : ∀ᶠ a in ctx.l, z a ∈ x.RowBall (y a))
include rz hz

private theorem access_shift :
    RunsR (middle x.k) ctx (fun a =>
      readout (x.g (y a).1) (x.shift (y a)) (z a)) := by
  have ev := (e.tendsto.eventually x.working).and hz
  have t := x.toW e
  have drift := x.access_slip t ((x.runs_halfLen Runs.n IsPoly.self).lift t) rz
    (ev.mono fun _ h => h.1.inner h.2)
  refine runs_readout_mul (g := fun a => x.g (y a).1) ?_ drift ?_ ?_
  · simp only [x.slip_eval, id_eq]
    exact x.access_call x.low_middle (x.extR.trans e) rz
      (ev.mono fun _ h => ball_subset_ball h.1.wide h.2)
  · simp only [x.slip_eval, id_eq]
    exact ev.mono fun _ h =>
      h.1.toRow.call_control.regular _ (ball_subset_ball h.1.call_small h.2)
  · exact ev.mono fun _ h => h.1.calm.drift_reg (h.1.inner h.2) _ _

private theorem access_finish {i} (ri : Runs .nc ctx i)
    (hi : ∀ᶠ a in ctx.l, i a ≤ (x.finish (y a)).len) :
    RunsR (middle x.k) ctx (fun a =>
      readout (x.g (y a).1) ((x.finish (y a)).loc (i a)) (z a)) := by
  have ev := (e.tendsto.eventually x.working).and hz
  have rw := x.access_shift e rz hz
  exact runs_readout_mul
    (x.access_side e (!x.fwd) ri hi (runs_eval rz rw)
      (ev.mono fun a h => h.1.inner (z := z a) h.2)) rw
    ((ev.and hi).mono fun _ h => h.1.1.post_reg h.1.2 h.2)
    (ev.mono fun _ h => h.1.shift_reg h.2)

theorem access_row {i} (ri : Runs .nc ctx i)
    (hi : ∀ᶠ a in ctx.l, i a ≤ (x.rowPath (y a)).len) :
    RunsR (middle x.k) ctx (fun a =>
      readout (x.g (y a).1) ((x.rowPath (y a)).loc (i a)) (z a)) := by
  have inner := ((e.tendsto.eventually x.working).and hz).mono fun _ h => h.1.inner h.2
  have len : Runs .nc ctx (fun a => (x.pre (y a)).len) := x.runs_len e _
  have q := x.access_finish e rz hz (ri.sub (len.add (.const 1)))
    (hi.mono fun _ h => Nat.sub_le_iff_le_add'.mpr h)
  dsimp only [rowPath, Trail.link]
  refine RunsR.cases (ri.le len).up ?_ ?_
  · refine (x.access_side (e.trans (Ext.on _ _)) x.fwd (ri.on _) ctx.mem_on (rz.on _)
      (inner.filter_mono inf_le_left)).congr ?_
    refine ctx.mem_on.mono fun a h => ?_
    dsimp only
    rw [ite_eq_left (show i a ≤ (x.pre (y a)).len from h)]
  · refine (q.on _).congr (ctx.mem_on.mono fun a h => ?_)
    dsimp only
    rw [ite_eq_right h]

end Scene

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE
