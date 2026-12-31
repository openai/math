module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Trail
public import OAI.MathematicalPhysics.NewtonianGravity.RegMoreDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trace
public import OAI.MathematicalPhysics.NewtonianGravity.Three.SlotSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Triple Two Final NC Filter

variable {d : ℕ}

/-- Isolated point on an epoch cut, in B coordinates. -/
def atCut (c : EpochCut) (p : Loc d) : Pt d :=
  Split.A.change .B p.1.mass (c.here p)

/-- Particle positions after time t (ordinary start state, contacts allowed). -/
def positions (m : Triple.M) (x : Pt d) (t : ℝ) : Config (Fin 3) d :=
  let R := Split.B.reg m d
  Split.B.writeQ m (R.phys (R.flow (R.H x) t (R.ofOrd x))).1

open Harmonic

/-- Horizontal harmonic observable. -/
def harmonic (j : ℕ) (m : Triple.M) (q : Config (Fin 3) d) : ℂ :=
  ∑ a : Fin 3, (m a : ℂ) * plus (q a) ^ j

theorem continuous_harmonic (j : ℕ) :
    Continuous (Function.uncurry (harmonic (d := d) j)) := by
  unfold Function.uncurry harmonic
  fun_prop

/-- Horizontal moment integral along a step of an isolated triple passage. -/
def stepMoment (j : ℕ) (m : Triple.M) (x : Pt d) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, harmonic j m (positions m x s)

/-- Sequence of steps of an isolated triple passage, depending on input data. -/
structure Steps (d : ℕ) where
  count : ℕ
  /-- At boundaries i=0,...,count. In B coordinates; fixed axes, no scaling. -/
  x : ℕ → Loc d → Pt d
  /-- Signed times. Supply also a dummy entry at i=count (may take 0). -/
  t : ℕ → Loc d → ℝ

namespace Steps

variable (s : Steps d)

def duration (p : Loc d) : ℝ := ∑ i ∈ Finset.range s.count, s.t i p

def moment (j : ℕ) (p : Loc d) : ℂ :=
  ∑ i ∈ Finset.range s.count, stepMoment j p.1.mass (s.x i p) (s.t i p)

end Steps

/-- Data used in remote step estimates. -/
abbrev RemoteData (d : ℕ) := Triple.M × ℝ × Pt d × ℝ

/-- Remote coordinates valid at scaled positions. Used down to σ = 0.
The last scalar is the time. -/
def RemoteValid (w : RemoteData d) : Prop :=
  w.1.Pos ∧ ∃ y, (Split.B.remote w.1 w.2.1 d).PassOrd w.2.2.1 y w.2.2.2

/-- Passage in remote coordinates with data in a given compact. -/
def RemoteStep (K : Set (RemoteData d)) (σ : ℝ)
    (m : Triple.M) (x y : Pt d) (t : ℝ) : Prop :=
  (m, σ, shrink σ x, t) ∈ K ∧
    (Split.B.remote m σ d).PassOrd (shrink σ x) (shrink σ y) t

/-! ### Specification for a middle leg -/

/-- The isolated excursion, as an arrow from one epoch cut to another,
with steps. -/
structure Middle (d : ℕ) where
  dom : Set (Loc d)
  iso : Arr d
  steps : Steps d
  /-- Shrink factor for the outer position at each step
  (dummy entry requested also at i = step count). -/
  σ : ℕ → ℝ

namespace Middle

/-- Data to estimate on a buffer and compute, in addition to σ. -/
def readout (a : Middle d) (i : ℕ) (p : Loc d) :=
  (CE.readout (epochPrim d) a.iso p, a.steps.x i p, a.steps.t i p)

/-- Geometric properties at p. -/
structure GoodAt (c c' : EpochCut) (K : Set (RemoteData d))
    (a : Middle d) (p : Loc d) : Prop where
  src : c.At p
  dst : c'.At (a.iso.eval p)
  reg : a.iso.Reg (epochPrim d) (epochPrim d) p
  begin_eq : a.steps.x 0 p = atCut c p
  end_eq : a.steps.x a.steps.count p =
    mapPt (azimuth d (a.iso.yaw (epochPrim d) p)) (atCut c' (a.iso.eval p))
  duration_eq : a.steps.duration p = a.iso.clock (epochPrim d) p
  lower : 1 ≤ a.steps.duration p
  step : ∀ i < a.steps.count, RemoteStep K (a.σ i) p.1.mass
    (a.steps.x i p) (a.steps.x (i + 1) p) (a.steps.t i p)

/-- Uniform estimates on the excursion. -/
structure Bounded (c c' : EpochCut) (K : Set (RemoteData d)) (r H : ℝ)
    (a : Middle d) : Prop where
  count : (a.steps.count : ℝ) ≤ H
  shrink : ∀ i ≤ a.steps.count, r ≤ a.σ i ∧ a.σ i ≤ H
  good : ∀ p ∈ Metric.thickening r a.dom, GoodAt c c' K a p
  est : ∀ p ∈ Metric.thickening r a.dom,
    ∀ i ≤ a.steps.count, ABound r (a.readout i) p H

end Middle
end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two Final

variable {D : Dim} (I : D.Idx)

/-- The physical section for a trip anchor. -/
def anchorCrossing (a : Anchor D.d) : Crossing D :=
  (epochCrossing I a.cut).change I a.push a.prim

lemma CrossingAPI.anchor (h : CrossingAPI) (a : Anchor D.d) :
    (anchorCrossing I a).Valid I :=
  h.change (h.epoch I a.cut) a.push a.prim

lemma CrossingAPI.anchor_base (h : CrossingAPI) (c : EpochCut) :
    anchorCrossing I (.base D.d c) = epochCrossing I c :=
  h.change_one (h.epoch I c)

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Two Final Filter NC

variable {d : ℕ}

/-- Buffer of width L^(-u). -/
abbrev thick (u : ℝ) (s : ℕ → Set (Loc d)) (n : ℕ) :=
  Metric.thickening (scaleL n ^ (-u)) (s n)

/-- Fix the weight (not the scale) to that of a level or epoch primitive.
Only needed at the output, for effective evaluation of yaw. -/
def FixedWeight (g : ℕ → Prim d) : Prop :=
  (∀ᶠ n in atTop, (g n).wt = 0) ∨
  ∀ᶠ n in atTop, (g n).wt = (epochPrim d).wt

/-- The hypotheses on a trip family.
Each `t n` is recorded in physical order; we evaluate backwards if `rev`. -/
structure Routed (u : ℝ) (t : ℕ → Trip d) (rev : Bool)
    (s : ℕ → Set (Loc d)) : Prop where
  safe : Trip.Safe Atom.Legit (fun y => scaleL y.1 ^ (-u)) 1
    (wide atTop (thick u s)) (fun y => t y.1) rev Prod.snd
    (fun y => ((t y.1).map rev).eval y.2)
  nonempty : ∀ᶠ n in atTop, (t n).word ≠ []
  src : ∃ c, ∀ᶠ n in atTop, (t n).src.cut = c
  dst : ∃ c, ∀ᶠ n in atTop, (t n).dst.cut = c
  weight : FixedWeight (fun n => ((t n).finish rev).prim)
  predict {ι : Type} {C : Ctx ι} {x : ι → Loc d}
      (hn : Tendsto C.n C.l atTop) (hx : RunsR .nc C x)
      (hm : ∀ᶠ i in C.l, x i ∈ thick u s (C.n i)) :
    Trip.RunsDir C (fun i => t (C.n i)) rev x
  scale {ι : Type} {C : Ctx ι} {x : ι → Loc d}
      (hn : Tendsto C.n C.l atTop) (hx : RunsR .nc C x)
      (hm : ∀ᶠ i in C.l, x i ∈ thick u s (C.n i)) :
    RunsR .nc C (fun i => ((t (C.n i)).finish rev).prim.scale (x i).1)

/-- Bounds for one isolated arrow in the direction of use. -/
structure ReadAt (r H : ℝ) (g h : Prim d) (a : Arr d) (x : Loc d) : Prop where
  small : ‖x‖ ≤ H
  regular : ∀ y ∈ Metric.ball x r, a.Reg g h y
  bound : ABound r (CE.readout h a) x H

/-- Bounds and prediction for a family of isolated arrows. -/
structure Read (u : ℝ) (g h : ℕ → Prim d) (a : ℕ → Arr d)
    (s : ℕ → Set (Loc d)) : Prop where
  bounds : ∀ᶠ n in atTop, ∀ x ∈ thick u s n,
    ReadAt (scaleL n ^ (-u)) (scaleL n ^ u) (g n) (h n) (a n) x
  predict {ι : Type} {C : Ctx ι} {x : ι → Loc d}
      (hn : Tendsto C.n C.l atTop) (hx : RunsR .nc C x)
      (hm : ∀ᶠ i in C.l, x i ∈ thick u s (C.n i)) :
    RunsR .nc C (fun i => CE.readout (h (C.n i)) (a (C.n i)) (x i))

/-! ### Sandwich input -/

/-- Both directions of a trip available, on specified inputs on either side. -/
def PairRouted (u : ℝ) (t : ℕ → Trip d) (s t' : ℕ → Set (Loc d)) : Prop :=
  Routed u t false s ∧ Routed u t true t'

/-- Keep endpoints in fixed compact subsets of the epoch cuts. -/
def Middle.Ends (u : ℝ) (c c' : EpochCut) (m : ℕ → Middle d) : Prop :=
  ∃ K K' : Set (Loc d),
    IsCompact K ∧ (∀ x ∈ K, c.At x) ∧
    IsCompact K' ∧ (∀ x ∈ K', c'.At x) ∧
    ∀ᶠ n in atTop, ∀ x ∈ thick u (fun i => (m i).dom) n,
      x ∈ K ∧ (m n).iso.eval x ∈ K'

namespace Middle

/-- Specification of a middle leg, before sandwiching it between two
compact wings. Harmonic orders 2 through M. The exponent u
will be `k.lo 30700`. All steps in B coordinates. -/
structure Long (k : Knobs) (u : ℝ) (M : ℕ) (c c' : EpochCut)
    (a : ℕ → Middle d) : Prop where
  bounds : ∃ K, IsCompact K ∧ (∀ w ∈ K, RemoteValid w) ∧
    ∀ᶠ n in atTop, Bounded c c' K (scaleL n ^ (-u)) (scaleL n ^ u) (a n)
  moments : Slot.LargeMoments k M (fun n => (a n).dom) (fun n => (a n).steps.moment)
  nc_count {α : Type} {C : Ctx α} (ht : Tendsto C.n C.l atTop) :
    Runs .nc C (fun j => (a (C.n j)).steps.count)
  nc {α : Type} {C : Ctx α} (ht : Tendsto C.n C.l atTop)
      {p : α → Loc d} (hp : RunsR .nc C p)
      (hb : ∀ᶠ j in C.l, p j ∈ Metric.thickening (scaleL (C.n j) ^ (-u)) (a (C.n j)).dom)
      {i : α → ℕ} (hi : Runs .nc C i)
      (hle : ∀ᶠ j in C.l, i j ≤ (a (C.n j)).steps.count) :
    RunsR .nc C (fun j => ((a (C.n j)).σ (i j), (a (C.n j)).readout (i j) (p j)))
  ends : Ends u c c' a
  clock : ∀ᶠ n in atTop, ∀ x ∈ (a n).dom,
    4 * scaleL n ^ k.ρ ≤ (a n).iso.clock (epochPrim d) x
  backward : Read u (fun _ => epochPrim d) (fun _ => epochPrim d)
    (fun n => (a n).iso⁻¹) (fun n => (a n).iso.eval '' (a n).dom)

end Middle

/-- Data of a sandwich (parabolic excursion with its wings). `s` gives
the starting points required. `front` and `rear` are trips; for each we
specify sets at both ends (`In` at its source, `Out` at its destination).
Everything ordered by increasing time. -/
structure Sandwich (d : ℕ) where
  front : ℕ → Trip d
  mid : ℕ → Middle d
  rear : ℕ → Trip d
  s : ℕ → Set (Loc d)
  c : EpochCut
  c' : EpochCut
  frontIn : ℕ → Set (Loc d)
  frontOut : ℕ → Set (Loc d)
  rearIn : ℕ → Set (Loc d)
  rearOut : ℕ → Set (Loc d)

namespace Sandwich
variable (q : Sandwich d)

def src (n : ℕ) : Anchor d := (q.front n).src

def dst (n : ℕ) : Anchor d := (q.rear n).dst

def iso (n : ℕ) : Arr d :=
  (q.rear n).go * ((q.mid n).iso * (q.front n).go)

structure Ready (k : Knobs) (M : ℕ) : Prop where
  front : PairRouted (k.lo 40700) q.front q.frontIn q.frontOut
  mid : Middle.Long k (k.lo 30700) M q.c q.c' q.mid
  rear : PairRouted (k.lo 40700) q.rear q.rearIn q.rearOut
  seams : ∀ᶠ n in atTop,
    (q.front n).dst = .base d q.c ∧ (q.rear n).src = .base d q.c'
  reaches : ∀ᶠ n in atTop, ∀ x ∈ q.s n,
    let y := (q.front n).go.eval x
    x ∈ q.frontIn n ∧ y ∈ q.frontOut n ∧ y ∈ (q.mid n).dom ∧
    (q.mid n).iso.eval y ∈ q.rearIn n ∧ (q.iso n).eval x ∈ q.rearOut n

end Sandwich

/-! ### Outputs -/

/-- Slot for an ordinary trip (through, detector, terminal wing). -/
structure ShortResult (D : Dim) (k : Knobs) (t : ℕ → Trip D.d) (rev : Bool)
    (s : ℕ → Set (Loc D.d)) : Prop where
  read : Read (k.lo 40500)
    (fun n => ((t n).start rev).prim) (fun n => ((t n).finish rev).prim)
    (fun n => (t n).map rev) s
  slot (I : D.Idx) (dom : ℕ → Set (Loc D.d))
      (hs : ∀ᶠ n in atTop, dom n ⊆ thick (k.lo 40500) s n) :
    ∃ r, SlotSpec k (k.lo 40000) I
      (fun n => anchorCrossing I ((t n).start rev))
      (fun n => anchorCrossing I ((t n).finish rev))
      (fun n => ⟨(t n).map rev, !rev, dom n⟩) r

/-- Slot for a sandwich. In addition to stronger conclusions on the
specified set, we get the isolated bounds in both directions. -/
structure LongResult (D : Dim) (k : Knobs) (M : ℕ) (q : Sandwich D.d) : Prop where
  forward : Read (k.lo 30600) (fun n => (q.src n).prim) (fun n => (q.dst n).prim)
    q.iso q.s
  backward : Read (k.lo 30600) (fun n => (q.dst n).prim) (fun n => (q.src n).prim)
    (fun n => (q.iso n)⁻¹) (fun n => (q.iso n).eval '' q.s n)
  clock : ∀ᶠ n in atTop, ∀ x ∈ q.s n,
    2 * scaleL n ^ k.ρ ≤ (q.iso n).clock (q.dst n).prim x
  slot (I : D.Idx) :
    ∃ r, SlotSpec k (k.lo 30500) I
      (fun n => anchorCrossing I (q.src n)) (fun n => anchorCrossing I (q.dst n))
      (fun n => ⟨q.iso n, true, thick (k.lo 30600) q.s n⟩) r ∧
      Slot.Amplified k M q.s r

structure SlotTheorem (D : Dim) (k : Knobs) : Prop where
  short {t rev s} (h : Routed (k.lo 40700) t rev s) : ShortResult D k t rev s
  long {M} {q : Sandwich D.d} (h : q.Ready k M) : LongResult D k M q

/-- Perturbation theorem for the two kinds of slots we require. -/
def Slots : Prop :=
  ∀ D, ∀ᶠ k in hierarchy, SlotTheorem D k

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Triple Two Final Filter NC

structure Track (d : ℕ) where
  src : Anchor d
  dst : Anchor d
  iso : Arr d
  forward : Bool
  steps : Steps d
  remote : ℕ → Bool
  σ : ℕ → ℝ

namespace Track

variable {d : ℕ}

def move (t : Track d) (s : Set (Loc d)) : Move d where
  iso := t.iso
  forward := t.forward
  dom := s

/-! ### Ordinary and remote steps -/

abbrev LocalData (d : ℕ) := Triple.M × Pt d × ℝ

def LocalValid (w : LocalData d) : Prop :=
  w.1.Pos ∧ ∃ y, Split.B.Pass w.1 w.2.2 w.2.1 y

def LocalStep (K : Set (LocalData d)) (m : Triple.M) (x y : Pt d) (t : ℝ) : Prop :=
  (m, x, t) ∈ K ∧ Split.B.Pass m t x y

/-- Compact ranges uniform over all steps and scales. -/
structure Ranges (d : ℕ) where
  /-- Data for ordinary (i.e. non-remote) steps. Like all steps,
  these may include binary contacts in the interior. -/
  here : Set (LocalData d)
  here_compact : IsCompact here
  here_valid : ∀ x ∈ here, LocalValid x
  far : Set (RemoteData d)
  far_compact : IsCompact far
  far_valid : ∀ x ∈ far, RemoteValid x

def Step (R : Ranges d) (remote : Bool) (σ : ℝ)
    (m : Triple.M) (x y : Pt d) (t : ℝ) : Prop :=
  bif remote then RemoteStep R.far σ m x y t
  else σ = 1 ∧ LocalStep R.here m x y t

/-! ### Points at anchors -/

/-- Initial or final point. It accounts for the yaw in the change from
anchor to epoch coordinates. -/
def point (a : Anchor d) (p : Loc d) : Pt d :=
  mapPt (azimuth d (a.push.yaw (epochPrim d) p)) (atCut a.cut (a.push.eval p))

/-- Compact range on an endpoint epoch cut. -/
structure EndRange (d : ℕ) where
  cut : EpochCut
  K : Set (Loc d)
  compact : IsCompact K
  valid : ∀ x ∈ K, cut.At x

structure EndOK (r H : ℝ) (K : EndRange d) (a : Anchor d) (p : Loc d) : Prop where
  mem : a.push.eval p ∈ K.K
  reg : a.Reg p
  bound : ABound r (CE.readout (epochPrim d) a.push) p H

/-! ### Geometry and estimates -/

/-- Specification at an input.

* Endpoint ranges `K` and `K'` (cut equalities given separately).
* Step indices 0 through count−1; states at boundaries 0 through count.
  For indexing convenience we also request a dummy duration and shrink
  factor at the last boundary.
* The *total* duration must have a specified sign, not necessarily
  individual steps.
* Only on the source side do we request estimates on the gauge.
-/
structure At (r H : ℝ) (K K' : EndRange d) (R : Ranges d) (t : Track d)
    (p : Loc d) : Prop where
  read : ReadAt r H t.src.prim t.dst.prim t.iso p
  src : EndOK r H K t.src p
  dst : EndOK r H K' t.dst (t.iso.eval p)
  start : t.steps.x 0 p = point t.src p
  finish : t.steps.x t.steps.count p =
    mapPt (azimuth d (t.iso.yaw t.dst.prim p)) (point t.dst (t.iso.eval p))
  duration : t.steps.duration p + t.src.push.clock (epochPrim d) p =
    t.iso.clock t.dst.prim p + t.dst.push.clock (epochPrim d) (t.iso.eval p)
  signed : r ≤ (bif t.forward then t.steps.duration p else -(t.steps.duration p))
  step : ∀ i < t.steps.count, Step R (t.remote i) (t.σ i)
    p.1.mass (t.steps.x i p) (t.steps.x (i + 1) p) (t.steps.t i p)
  scale : ABound r t.src.prim.scale p.1 H
  invScale : ABound r (fun z => (t.src.prim.scale z)⁻¹) p.1 H
  wt : ‖t.src.prim.wt‖ ≤ H
  count_pos : 0 < t.steps.count
  count : (t.steps.count : ℝ) ≤ H
  shrink : ∀ i ≤ t.steps.count, r ≤ t.σ i ∧ t.σ i ≤ H
  bound_x : ∀ i ≤ t.steps.count, ABound r (t.steps.x i) p H
  bound_t : ∀ i ≤ t.steps.count, ABound r (t.steps.t i) p H

/-! ### NC access -/

structure StepNC {ι : Type} (C : Ctx ι) (t : ι → Track d) (p : ι → Loc d)
    (i : ι → ℕ) : Prop where
  remote : Runs .nc C (fun j => (t j).remote (i j))
  shrink : RunsR .nc C (fun j => (t j).σ (i j))
  state : RunsR .nc C (fun j => (t j).steps.x (i j) (p j))
  time : RunsR .nc C (fun j => (t j).steps.t (i j) (p j))

/-- Isolated NC access. -/
structure Fast {ι : Type} (C : Ctx ι) (t : ι → Track d)
    (p : ι → Loc d) : Prop where
  read : RunsR .nc C (fun j => CE.readout (t j).dst.prim (t j).iso (p j))
  src : RunsR .nc C (fun j => CE.readout (epochPrim d) (t j).src.push (p j))
  dst : RunsR .nc C (fun j => CE.readout (epochPrim d) (t j).dst.push
    ((t j).iso.eval (p j)))
  count : Runs .nc C (fun j => (t j).steps.count)
  step {i : ι → ℕ} (hi : Runs .nc C i) (hle : ∀ᶠ j in C.l, i j ≤ (t j).steps.count) :
    StepNC C t p i

/-! ### Contract -/

/-- Uniform properties of an isolated slot. -/
structure Good (u : ℝ) (t : ℕ → Track d) (s : ℕ → Set (Loc d)) : Prop where
  bounds : ∃ K K' : EndRange d, ∃ R, ∀ᶠ n in atTop,
    (t n).src.cut = K.cut ∧ (t n).dst.cut = K'.cut ∧ ∀ p ∈ thick u s n,
      At (scaleL n ^ (-u)) (scaleL n ^ u) K K' R (t n) p
  predict {ι : Type} {C : Ctx ι} {p : ι → Loc d}
      (hn : Tendsto C.n C.l atTop) (hp : RunsR .nc C p)
      (hm : ∀ᶠ i in C.l, p i ∈ thick u s (C.n i)) :
    Fast C (fun i => t (C.n i)) p

end Track

/-- Perturbation theorem at any pair of ranks after that used for prediction.
The output power budget exponent is larger than the input one (rank `a`
earlier than rank `b`). -/
def Perturb : Prop :=
  ∀ (D : Dim) (a b : ℕ), 28500 < a → a < b →
    ∀ᶠ k in hierarchy, ∀ (I : D.Idx) (t : ℕ → Track D.d) (s),
      Track.Good (k.lo b) t s →
      ∃ r, SlotSpec k (k.lo a) I
        (fun n => anchorCrossing I (t n).src)
        (fun n => anchorCrossing I (t n).dst)
        (fun n => (t n).move (s n)) r ∧
        ∀ n j x, (r n).h j x = Harmonic.damp j * (t n).steps.moment j x

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
