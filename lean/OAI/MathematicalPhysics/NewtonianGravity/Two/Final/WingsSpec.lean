module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.MatchSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

variable {d : ℕ}

/-- The legs that could be used on this side. -/
def choices (P : Plant d) (b : Bool) : Set (Option (SyncBranch d)) :=
  {l | ∀ t ∈ l, t ∈ P.legs b}

/-- Wide positions, inside covered bands (including some of the buffer). -/
def wide (P : Plant d) (l : Option (SyncBranch d)) (u : Rn d) : Prop :=
  ‖u‖ < P.R ∧ ∀ t ∈ l, (u, 0) ∈ Metric.thickening (P.buffer/2) t.dom

/-- Depth anchor. -/
def outer (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (i : ℕ) : Anchor d :=
  P.port (bif l.isSome then none else some b) i

/-- From seat coordinates (unscaled) to coordinates on the wing's outer anchor.
This accounts for the leg, if any. -/
def seat (P : Plant d) (l : Option (SyncBranch d)) (i : ℕ) (z : Loc d) : Loc d :=
  let q := (z.2.1, P.τ i • z.2.2)
  (z.1, l.elim q (fun t => t.word.act q))

/-- Root cut point via the extended finite column; mask says whether to include
a leg. Argument in root units. -/
def point (P : Plant d) (b mask : Bool) (i : ℕ) (y : Loc d) : Loc d :=
  (P.seat b 0).push.eval (y.1, (bif mask then P.coLeg else P.co) b i y)

/-- Unscaled to root units. -/
def units (P : Plant d) (i : ℕ) (z : Loc d) : Loc d :=
  (z.1, P.τ i ^ 3 • z.2.1, z.2.2)

/-- Root cut point from unscaled seat coordinates. -/
def here (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (i : ℕ) (z : Loc d) : Loc d :=
  point P b l.isSome i (units P i z)

/-- Wing. Run toward root with `rev=b`. -/
def trip (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (i : ℕ) : Trip d :=
  let c := l.elim (P.col b i) (fun t => P.reach b t i)
  .oriented b (outer P b l i) (.base d P.cut) c.word

/-- The one-atom trip. -/
def single (a : Atom d) : Trip d :=
  ⟨.base d a.src, .base d a.dst, [a]⟩

/-- Continued wing. -/
def further (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (a : Atom d)
    (i : ℕ) : Trip d :=
  (trip P b l i).concat b (single a)

/-- Join of two wings by an atom: sending column, root passage, receiving column.
Each column includes a leg when specified. -/
def join (P : Plant d) (l : Bool → Option (SyncBranch d)) (a : Atom d) (i : ℕ) : Trip d :=
  (further P false (l false) a i).append (trip P true (l true) i)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

/-!
## Travel on wings

The trip estimates we need for continued wings and compact joins, and
their use as part of columns, including during detection.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

open Filter NC Metric

variable {d : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- NC prediction from NC inputs, for sufficiently large depth. -/
def Fast [Coord E] [Coord F] (s : ℕ → Set E) (f : ℕ → E → F) : Prop :=
  ∃ n, ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃i : α → ℕ⦄ ⦃x : α → E⦄,
    Runs .nc C i → C.Poly i → RunsR .nc C x → (∀ᶠ a in C.l, n ≤ i a ∧ x a ∈ s (i a)) →
    RunsR .nc C (fun a => f (i a) (x a))

/-- A power width around the given sets. -/
def thick {X : Type} [PseudoMetricSpace X] (P : Plant d) (D : ℕ) (s : ℕ → Set X) (i : ℕ) :=
  thickening (P.τ i ^ D) (s i)


/-- Power analytic bounds and parallel prediction. -/
structure Power [Coord E] [Coord F] (P : Plant d) (D : ℕ)
    (s : ℕ → Set E) (f : ℕ → E → F) : Prop where
  est : AEst (OAI.MathematicalPhysics.NewtonianGravity.wide atTop s) Prod.snd (fun z => P.τ z.1 ^ D)
    (fun z => f z.1) (fun z => (P.τ z.1 ^ D)⁻¹)
  fast : Fast s f


/-- Readouts in oriented final coordinates. Duration and rotation at
the **physical** cuts are recovered at the marks (first and last),
rather than in these coordinates. -/
def read (T : ℕ → Trip d) (rev : Bool) (i : ℕ) (x : Loc d) : Loc d × ℝ × ℝ :=
  let A := (T i).map rev
  let g := ((T i).finish rev).prim
  (A.eval x, A.clock g x, A.yaw g x)

abbrev Safe (P : Plant d) (D : ℕ) (l : Filter ℕ) (T : ℕ → Trip d)
    (rev : Bool) (s : ℕ → Set (Loc d)) : Prop :=
  Trip.Safe Atom.Legit (fun z => P.τ z.1) D (OAI.MathematicalPhysics.NewtonianGravity.wide l s)
    (fun z => T z.1) rev Prod.snd (fun z => ((T z.1).map rev).eval z.2)

/-- Estimates and parallel evaluation, including random access,
over the specified sets. -/
structure Service (P : Plant d) (D : ℕ) (T : ℕ → Trip d) (rev : Bool)
    (s : ℕ → Set (Loc d)) : Prop where
  safe : Safe P D atTop T rev s
  fast : ∃ n, Trip.FastOn T rev (fun i => {x | n ≤ i ∧ x ∈ s i})
  params : ∀ᶠ i in atTop, ∀ x ∈ s i, x.1 ∈ P.patch


/-- Buffered power estimates. They hold even on a power-width thickening
(thus, e.g., fixed-order derivatives can be taken by finite differences). -/
structure Travel (P : Plant d) (D : ℕ) (T : ℕ → Trip d) (rev : Bool)
    (s : ℕ → Set (Loc d)) : Prop where
  service : Service P D T rev (thick P D s)
  read : Power P D (thick P D s) (Wing.read T rev)

/-- A global, unbuffered version, with path estimates at **all**
parameters under consideration and prediction on compact subsets in
the interior. -/
structure Reliable (P : Plant d) (D : ℕ) (T : ℕ → Trip d) (rev : Bool)
    (s : ℕ → Set (Loc d)) : Prop where
  safe : Safe P D ⊤ T rev s
  fast {K : Set Param} (hk : IsCompact K) (h : K ⊆ interior P.patch) :
    Trip.FastOn T rev (fun i => {x ∈ s i | x.1 ∈ K})


/-! Domains for the global estimates. An atom continued at the root
must connect on its core, and likewise for a join. -/

/-- Exact wing domain, in depth-anchor coordinates. -/
def domain (P : Plant d) (l : Option (SyncBranch d)) (i : ℕ) : Set (Loc d) :=
  P.patch ×ˢ l.elim (P.thin i) (fun t => t.word.act '' P.band t i)

/-- Reduction to the root cut by the actual trip. -/
def go (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (i : ℕ) : Loc d → Loc d :=
  ((trip P b l i).map b).eval

/-- Root atom input. -/
def entry (b : Bool) (a : Atom d) (x : Loc d) : Loc d :=
  bif b then (a.map⁻¹).eval x else x


def active (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (a : Atom d) (i : ℕ) :
    Set (Loc d) :=
  {x ∈ domain P l i | entry b a (go P b l i x) ∈ a.core}

def both (P : Plant d) (l : Bool → Option (SyncBranch d)) (a : Atom d) (i : ℕ) :
    Set (Loc d) :=
  {x ∈ active P false (l false) a i | (join P l a i).go.eval x ∈ domain P (l true) i}

structure Global (P : Plant d) (D : ℕ) : Prop where
  outward (b) : ∀ l ∈ choices P b, ∀ a : Atom d, a.Legit →
    (bif b then a.dst else a.src) = P.cut →
    Reliable P D (further P b l a) b (active P b l a)
  joint (l) : (∀ b, l b ∈ choices P b) → ∀ a : Atom d, a.Legit →
    a.src = P.cut → a.dst = P.cut →
    Reliable P D (join P l a) false (both P l a)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

open Filter Metric NC

variable {d : ℕ}

/-- Project to zero root-wide. -/
def zeroY (x : Loc d) : Loc d := (x.1, 0, x.2.2)

/-- Along the continuation atom. -/
def along (b : Bool) (a : Atom d) : Arr d :=
  bif b then a.map⁻¹ else a.map

/-- Limiting continuation, in root units. -/
def last (P : Plant d) (b : Bool) (a : Atom d) : Loc d → Loc d :=
  (along b a).eval ∘ Match.root P b

/-- Continuation on the extended finite column, in root units. -/
def extended (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (a : Atom d)
    (i : ℕ) : Loc d → Loc d :=
  (along b a).eval ∘ point P b l.isSome i


/-- An interior seat patch. -/
structure Seat (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (q : Loc d) : Prop where
  leg : l ∈ choices P b
  params : q.1 ∈ interior P.patch
  narrow : ‖q.2.2‖ < P.R
  wide : Wing.wide P l q.2.1

/-- A continued wing patch. -/
structure Patch (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (a : Atom d)
    (q : Loc d) : Prop extends Seat P b l q where
  legit : a.Legit
  cut : (bif b then a.dst else a.src) = P.cut
  entry : Wing.entry b a (Match.root P b (zeroY q)) ∈ interior a.core


/-- Comparison estimates at a patch. In root units, high finite
regularity with power accuracy. Unscaled at a covered wide point, fixed
analytic buffers and convergence with derivatives to the plaque.
-/
structure Compared {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    (P : Plant d) (k N : ℕ) (q : Loc d)
    (g : Loc d → E) (f : ℕ → Loc d → E) : Prop where
  smooth : ContDiffAt ℝ (k+1) g (zeroY q)
  root : CEst k atTop (fun _ => zeroY q) 1 (fun i => f i - g) (fun i => P.τ i ^ N)
  plaque : CEst k atTop (fun _ => q) 1
    (fun i => f i ∘ units P i - g ∘ zeroY) (fun i => P.τ i ^ 3)
  seat : AEst atTop (fun _ => q) 1 (fun i => f i ∘ units P i) 1
  fast : ∃ r > 0, Fast (fun _ => closedBall q r) (fun i => f i ∘ units P i)


/-- Conclusions on one continuation. -/
structure Continuation (P : Plant d) (k N D : ℕ) (b : Bool) (l : Option (SyncBranch d))
    (a : Atom d) (q : Loc d) : Prop where
  compared : Compared P k N q (last P b a) (extended P b l a)
  travel : ∃ r > 0,
    Travel P D (further P b l a) b (fun i => seat P l i '' closedBall q r) ∧
    Travel P D (further P b l a) (!b)
      (fun i => (extended P b l a i ∘ units P i) '' closedBall q r) ∧
    ∀ᶠ i in atTop, ∀ z ∈ closedBall q r,
      seat P l i z ∈ active P b l a i ∧
      ((further P b l a i).map b).eval (seat P l i z) = extended P b l a i (units P i z)

/-- Hypotheses at the center of a patch for a join.
There is no transversality requirement here. -/
structure Exchange (P : Plant d) (l : Bool → Option (SyncBranch d)) (a : Atom d)
    (q : Bool → Loc d) : Prop where
  send : Patch P false (l false) a (q false)
  recv : Seat P true (l true) (q true)
  dst : a.dst = P.cut
  fits : a.map.eval (Match.root P false (zeroY (q false))) = Match.root P true (zeroY (q true))

def meets (P : Plant d) (l : Bool → Option (SyncBranch d)) (a : Atom d)
    (i : ℕ) (z : Bool → Loc d) : Prop :=
  a.map.eval (here P false (l false) i (z false)) = here P true (l true) i (z true)


/-- Wing travel and matching (conclusion for joins), on a fixed unscaled patch. -/
def CompactReturn (P : Plant d) (D : ℕ) (l : Bool → Option (SyncBranch d)) (a : Atom d)
    (q : Bool → Loc d) : Prop :=
  ∃ r > 0,
    (∀ b, Travel P D (join P l a) b
      (fun i => (fun z => seat P (l b) i (z b)) '' {z ∈ closedBall q r | meets P l a i z})) ∧
    ∀ᶠ i in atTop, ∀ z ∈ closedBall q r, meets P l a i z →
      seat P (l false) i (z false) ∈ both P l a i ∧
      (join P l a i).go.eval (seat P (l false) i (z false)) = seat P (l true) i (z true)

/-- Wing estimates. -/
structure Estimates (P : Plant d) (k N D : ℕ) : Prop extends Global P D where
  continuation {b l a q} : Patch P b l a q → Continuation P k N D b l a q
  compactReturn {l a q} : Exchange P l a q → CompactReturn P D l a q

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

/-!
## Estimate on a hyperbolic end

First reach the epoch cut for the end, by an atom continuation. This gives:

* All the wing estimates for continuations.
* Labels by orbit and phase, with extensions converging with derivatives
  in root units; in unscaled coordinates on a band, we have fixed analytic
  neighborhoods and parallel prediction.
* The ray longitude, as seen from level longitude at a seat (basic wing)
  or work (wing with leg). Here we have parallel prediction and an
  estimate with absolute power.

As elsewhere, unscaled evaluation on a wing with leg uses prescribed
seat coordinates (i.e., apply the exact leg word).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

namespace Access

variable {d : ℕ} (a : Access d) (P : Plant d)
variable (l : Option (SyncBranch d))

/-- Reading via the extended column (root units). -/
def finite (i : ℕ) : Loc d → HyperLabel d :=
  a.chart.label ∘ Wing.extended P a.recv l a.atom i

/-- Ray longitude relative to the wing's initial meridian. Depth argument. -/
def longitude (i : ℕ) (x : Loc d) : ℝ :=
  let A := (Wing.further P a.recv l a.atom i).map a.recv
  A.yaw (epochPrim d) x + a.chart.yaw (A.eval x)

end Access

namespace Wing

open Filter Metric

variable {d : ℕ}

structure EndPatch (P : Plant d) (k N D : ℕ) (a : Access d)
    (l : Option (SyncBranch d)) (u : Rn d) : Prop where
  patch : Patch P a.recv l a.atom (P.p, u, a.X)
  label : Compared P k N (P.p, u, a.X) (a.limit P) (a.finite P l)
  longitude : ∃ r > 0,
    let K := closedBall (P.p, u, a.X) r
    Power P D (thick P D (fun i => seat P l i '' K)) (a.longitude P l) ∧
    Power P D (fun _ => K) (fun i => a.longitude P l i ∘ seat P l i) ∧
    ∃ J, IsCompact J ∧ J ⊆ a.chart.source ∧ ∀ᶠ i in atTop, ∀ z ∈ K,
      extended P a.recv l a.atom i (units P i z) ∈ J

def Hyperbolic (P : Plant d) (k N D : ℕ) : Prop :=
  ∀ a : Access d, a.Valid P → ∀ l ∈ choices P a.recv, ∀ u,
    wide P l u → EndPatch P k N D a l u

end Wing
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect

open Filter Set Metric
open scoped Topology ContDiff

variable {d : ℕ}

/-! ### Limiting joins -/

/-- Side (false: sending; true: receiving). -/
def side : Bool → (PC d →L[ℝ] Rn d)
  | false => ContinuousLinearMap.fst ℝ _ _
  | true => ContinuousLinearMap.snd ℝ _ _

/-- One endpoint. Argument `z` contains parameters and the wides on both sides;
argument `x` has both narrows. -/
def endpoint (b : Bool) (z : Loc d) (x : PC d) : Loc d :=
  (z.1, side b z.2, side b x)

/-- The join equation, output side of the atom in epoch coordinates. -/
def residual (P : Plant d) (a : Atom d) (z : Loc d) (x : PC d) : PC d :=
  a.map.f (Match.root P false (endpoint false z x)) -
    (Match.root P true (endpoint true z x)).2

/-- A transverse compact passage between plaques (when `z.2 = 0`), or the
analogous condition on its continued crossing. -/
structure Crossing (P : Plant d) (a : Atom d) (z : Loc d) (x : PC d) : Prop where
  legit : a.Legit
  src : a.src = P.cut
  dst : a.dst = P.cut
  params : z.1 ∈ interior P.patch
  wide : ‖z.2‖ < P.R
  narrow : ‖x‖ < P.R
  core : Match.root P false (endpoint false z x) ∈ interior a.core
  solve : residual P a z x = 0
  transverse : (fderiv ℝ (residual P a z) x).IsInvertible

/-- Join data. The graph outputs `(X^s, X^r)` in that order. -/
structure Join (d : ℕ) where
  atom : Atom d
  X : Loc d → PC d

/-- The off-diagonal wide Jacobians `D_{Y^r} X^s` and `D_{Y^s} X^r`
are invertible. -/
def Twist (X : Loc d → PC d) (z : Loc d) : Prop :=
  (fderiv ℝ (fun y => (X (z.1, z.2.1, y)).1) z.2.2).IsInvertible ∧
    (fderiv ℝ (fun y => (X (z.1, y, z.2.2)).2) z.2.1).IsInvertible

/-- Valid transverse join. -/
structure Join.At (J : Join d) (P : Plant d) (k : ℕ) (p : Param) : Prop where
  cd : ContDiffAt ℝ (k+1) J.X (p, 0)
  graph : ∀ᶠ z in 𝓝 (p, (0 : PC d)),
    Crossing P J.atom z (J.X z) ∧ Twist J.X z
  unique : ∀ᶠ w in 𝓝 ((p, 0), J.X (p, 0)),
    residual P J.atom w.1 w.2 = 0 → w.2 = J.X w.1

/-- Every transverse crossing of the plaques (presented by an atom) produces
a join. -/
def Graphs (P : Plant d) (k : ℕ) : Prop :=
  ∀ (a : Atom d) (p : Param) (x : PC d), Crossing P a (p, 0) x →
    ∃ J : Join d, J.At P k p ∧ J.atom = a ∧ J.X (p, 0) = x

/-! ### Jet sensitivity -/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One-jet (at wide origin) of parameter derivative is zero. -/
def Invisible (X : Loc d → F) (p v : Param) : Prop :=
  fderiv ℝ X (p, 0) (v, 0) = 0 ∧
    fderiv ℝ (fun y => fderiv ℝ X (p, y) (v, 0)) 0 = 0

end

/-- Joint jet sensitivity and spin readings at `J 0`. -/
structure Rank (P : Plant d) (J : Fin 3 → Join d) (p : Param) : Prop where
  joint (v : Param) : (∀ j, Invisible (J j).X p v) → v = 0
  spin : ¬ Invisible (fun z => ((J 0).X z).1) p ej
  weighted : ¬ Invisible (fun z => P.χ z.1 • ((J 0).X z).1) p ej

/-! ### Finite-depth readings

The same drawing works for **all** available bands; the depth threshold
can depend on placements. For an end with transfer (leg), the readings
are in nominal band coordinates, related to work coordinates by the
prescribed word. For detecting rotation we specialize to prescriptions
which are translations; we include the correction for changing from work
to band gauge (no correction if not translating in momentum).
-/

abbrev Legs (d : ℕ) := Bool → Option (SyncBranch d)

/-- Which column extensions (with/without transfer). -/
def mask (L : Legs d) (b : Bool) : Bool := (L b).isSome

/-- Narrow readings of a join at finite depths. -/
structure Draw (d : ℕ) where
  X : (Bool → Bool) → ℕ → Loc d → PC d

namespace Draw

variable (D : Draw d) (P : Plant d)

/-- Root-unit narrow readings; argument uses **level** wides. -/
def read (L : Legs d) (i : ℕ) (z : Loc d) : PC d :=
  D.X (mask L) i (z.1, P.τ i ^ 3 • z.2)

/-- Level position at the actual input or output of the call. -/
def place (L : Legs d) (b : Bool) (i : ℕ) (z : Loc d) : Loc d :=
  Wing.seat P (L b) i (endpoint b z (D.read P L i z))

end Draw

/-- Reduced comparison call including its lift. -/
def call (P : Plant d) (J : Join d) (L : Legs d) (i : ℕ) : Arr d :=
  (Wing.join P L J.atom i).go

/-- Interior position for this use of the two columns. -/
structure Fits (P : Plant d) (L : Legs d) (u : PC d) : Prop where
  legs (b : Bool) : L b ∈ Wing.choices P b
  wide (b : Bool) : Wing.wide P (L b) (side b u)

/-- Legs that prescribe translations. -/
def Translations (L : Legs d) : Prop :=
  ∀ b, ∀ t ∈ L b, ∀ z, t.word.act z = z + t.word.act 0

def offset (L : Legs d) (b : Bool) : PC d :=
  match L b with
  | some t => t.word.act 0
  | none => 0

/-- Finite-depth approximation and agreement as actual graphs.
Companion statements in Wings also give prediction throughout buffers. -/
structure Draw.Valid (D : Draw d) (P : Plant d) (k N : ℕ)
    (J : Join d) (p : Param) : Prop where
  rate (m) : CEst k atTop (fun _ => (p, 0)) (fun _ => 1)
    (fun i => D.X m i - J.X) (fun i => P.τ i ^ N)
  agrees (L : Legs d) (u : PC d) : Fits P L u →
    ∀ᶠ w in atTop ×ˢ 𝓝 (p, u),
      (call P J L w.1).Reg (P.gauge w.1) (P.gauge w.1) (D.place P L false w.1 w.2) ∧
        (call P J L w.1).eval (D.place P L false w.1 w.2) = D.place P L true w.1 w.2

/-! ### Measurements -/

/-- Coordinate of a pair of vectors. -/
abbrev Axis (d : ℕ) := Bool × Fin d

def coord (a : Axis d) (x : PC d) : ℝ := side a.1 x a.2

def unit : Axis d → PC d
  | (false, a) => eQ a
  | (true, a) => eP a

def signed (a : Axis d) (x : PC d) : ℝ :=
  if a.1 then -coord a x else coord a x

namespace Draw

variable (D : Draw d) (P : Plant d)

/-- Variation of the pair of root-unit narrow readings at fixed level wides. -/
def variation (L : Legs d) (i : ℕ) (z : Loc d) (v : Param) : PC d :=
  fderiv ℝ (D.read P L i) z (v, 0)

/-- Analogous spin variation when both readings have the depth action factor
`S_i / τ²`. -/
def weighted (L : Legs d) (i : ℕ) (z : Loc d) : PC d :=
  fderiv ℝ (fun w => P.factor i w.1 • D.read P L i w) z (ej, 0)

/-- Direct variation. Here we take actual output in level coordinates and
differentiate with actual input (all coordinates) fixed, at a point on our
graph. -/
def direct (J : Join d) (L : Legs d) (i : ℕ) (z : Loc d) (v : Param) : PC d :=
  fderiv ℝ (call P J L i).f (D.place P L false i z) (v, 0)

/-- Change in level longitude (primitive gauge) on the call; for use
with translations only. For a leg
prescribing `z ↦ z + (a, b)` we include the gauge change to interpret
the end in the corresponding band coordinates. The nominal translation
has scalar `S (b·u)` by choice of constant, so induces a longitude
shift `-∂ⱼS (b·u)` when oriented **from** band coordinates
(use at the sending end, and the opposite at the receiving one). -/
def yaw (J : Join d) (L : Legs d) (i : ℕ) (z : Loc d) : ℝ :=
  (call P J L i).yaw (P.gauge i) (D.place P L false i z) -
    fderiv ℝ (P.S i) z.1 ej * ((offset L false).2 ⬝ᵥ z.2.1 - (offset L true).2 ⬝ᵥ z.2.2)

/-- Derivative in a (level) wide coordinate of the yaw increment. -/
def yawSlope (J : Join d) (L : Legs d) (i : ℕ) (z : Loc d) (a : Axis d) : ℝ :=
  fderiv ℝ (D.yaw P J L i) z (0, unit a)

end Draw

/-- Level yaw derivative equals ±τ³ times the corresponding
weighted variation, which is uniformly bounded (with derivatives
through `k - 1`), in fact convergent. -/
def Gauge (P : Plant d) (k N : ℕ) : Prop :=
  ∀ (J : Join d) (p : Param), J.At P k p → ∀ (D : Draw d), D.Valid P k N J p →
    ∀ (L : Legs d) (u : PC d), Fits P L u → Translations L →
      (∀ᶠ w in atTop ×ˢ 𝓝 (p, u), ∀ a : Axis d,
        D.yawSlope P J L w.1 w.2 a = P.τ w.1 ^ 3 * signed a (D.weighted P L w.1 w.2)) ∧
      CConv (k.pred) atTop (p, u) (D.weighted P L)
        (fun z => fderiv ℝ (fun w => P.χ w.1 • J.X w) (z.1, 0) (ej, 0))

abbrev Node (d : ℕ) := Fin (2*d + 1)

/-- Determines affines; equivalently, spans affinely. -/
def Spans (u : Node d → PC d) : Prop :=
  ∀ r : ℝ, ∀ f : PC d →L[ℝ] ℝ, (∀ n, r + f (u n) = 0) → r = 0 ∧ f = 0

/-- Spanning dyadic nodes within arbitrary open sets. They can therefore
be placed at individually separated positions before realizing the installation
(select the open sets on both sides mutually disjoint as needed; the same for
other roles), with disjoint dyadic bands reserved. -/
def Reservation : Prop :=
  ∀ {d} (opens : Node d → Set (PC d)), (∀ n, (interior (opens n)).Nonempty) →
    ∃ u : Node d → PC d, Spans u ∧ (∀ n, u n ∈ opens n) ∧
      ∀ n a, IsDyad ((u n).1 a) ∧ IsDyad ((u n).2 a)

/-- Pairs of level wide positions, with the legs used there. -/
structure Grid (d : ℕ) where
  u : Node d → PC d
  legs : Node d → Legs d

structure Grid.Valid (g : Grid d) (P : Plant d) : Prop where
  spans : Spans g.u
  fits (n) : Fits P (g.legs n) (g.u n)

structure Grid.Shift (g : Grid d) (P : Plant d) : Prop extends g.Valid P where
  translates (n) : Translations (g.legs n)

/-! ### Measurement bounds -/

/-- A selection with positive margin is available in two versions:
a *fixed* selection at the reference parameters; on a fixed neighborhood
the selection may depend on parameters and depth (with uniform margin). -/
structure Selection {A : Type} (p : Param) (ok : A → ℝ → ℕ → Param → Prop) : Prop where
  fixed : ∃ a, ∃ δ > 0, ∀ᶠ i in atTop, ok a δ i p
  uniform : ∃ δ > 0, ∀ᶠ w in atTop ×ˢ 𝓝 p, ∃ a, ok a δ w.1 w.2

/-- Smaller bands of size δ. Also allows a parameter displacement (δτ³). -/
def band (P : Plant d) (δ : ℝ) (i : ℕ) (p : Param) (u : PC d) : Set (Loc d) :=
  closedBall p (δ * P.τ i ^ 3) ×ˢ closedBall u δ

/-- The three scalar readings norm all parameter variations with lower bound
`c`. Also stating the determinant bound. -/
structure Measures (c : ℝ) (f : Param → Fin 3 → ℝ) : Prop where
  lower (v : Param) : c * ‖v‖ ≤ ‖f v‖
  determinant : ∃ M : Param →ₗ[ℝ] Param, (∀ v, M v = (f v 0, f v 1, f v 2)) ∧ c ^ 3 ≤ |M.det|

section

variable {A : Type} (P : Plant d) (p : Param)

/-- Three independent scalar readings, one choice of label and node
per role. -/
def TripleTest (k : ℕ) (g : Fin 3 → A → Grid d)
    (read : A → Legs d → ℕ → Loc d → Param → ℝ) : Prop :=
  Selection p fun (a : Fin 3 → A × Node d) δ i q =>
    ∀ z : Fin 3 → Loc d, (∀ j, z j ∈ band P δ i q ((g j (a j).1).u (a j).2)) →
      Measures (δ * P.τ i ^ k) (fun v j =>
        read (a j).1 ((g j (a j).1).legs (a j).2) i (z j) v)

/-- One scalar reading. -/
def SingleTest (k : ℕ) (g : A → Grid d)
    (read : A → Legs d → ℕ → Loc d → ℝ) : Prop :=
  Selection p fun (a : A × Node d) δ i q =>
    ∀ z ∈ band P δ i q ((g a.1).u a.2),
      δ * P.τ i ^ k ≤ |read a.1 ((g a.1).legs a.2) i z|

end

/-- Measurement conclusions (for triples of joins and drawings,
with rank and validity as in `Plant.Sensitive`):
* Three narrow readings with inverse O(τ⁻³), determinant bounded below
  by cτ⁹ (root units).
* Two spin readings, unweighted and weighted, and consequently yaw control.
* Three *direct* readings with inverse O(τ⁻⁴) (level units).
-/
structure Detected (P : Plant d) (p : Param)
    (J : Fin 3 → Join d) (D : Fin 3 → Draw d) : Prop where
  narrow (g : Fin 3 → Fin 3 × Axis d → Grid d) (hg : ∀ j a, (g j a).Valid P) :
    TripleTest P p 3 g fun a L i z v =>
      coord a.2 ((D a.1).variation P L i z v)
  spin (g : Fin d → Grid d) (hg : ∀ a, (g a).Valid P) :
    SingleTest P p 3 g fun a L i z =>
      ((D 0).variation P L i z ej).1 a
  weighted (g : Fin d → Grid d) (hg : ∀ a, (g a).Valid P) :
    SingleTest P p 3 g fun a L i z =>
      ((D 0).weighted P L i z).1 a
  slider (g : Fin d → Grid d) (hg : ∀ a, (g a).Shift P) :
    SingleTest P p 6 g fun a L i z =>
      (D 0).yawSlope P (J 0) L i z (false, a)
  direct (g : Fin 3 → Fin 3 × Axis d → Grid d) (hg : ∀ j a, (g j a).Shift P) :
    TripleTest P p 4 g fun a L i z v =>
      coord a.2 ((D a.1).direct P (J a.1) L i z v)

/-- Sensitivity part of the common-section theorem. -/
structure _root_.OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Plant.Sensitive (P : Plant d) (k N : ℕ) : Prop where
  graphs : Graphs P k
  /-- Joint sensitivity. In particular the tests persist on some parameter patch. -/
  rank : ∃ J : Fin 3 → Join d, ∀ᶠ p in 𝓝 P.p,
    (∀ j, (J j).At P k p) ∧ Rank P J p
  gauge : Gauge P k N
  detected (p : Param) (J : Fin 3 → Join d) (D : Fin 3 → Draw d) :
    (∀ j, (J j).At P k p) → Rank P J p →
    (∀ j, (D j).Valid P k N (J j) p) → Detected P p J D

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

namespace Detect

open Filter Metric

def Draw.Precise {d : ℕ} (D : Draw d) (P : Plant d) (C : ℕ) (J : Join d) (p : Param) : Prop :=
  ∀ (L : Legs d) (u : PC d), Fits P L u →
    AEst atTop (fun _ => (p, u)) 1 (D.read P L) 1 ∧
    ∃ r > 0,
      Wing.Fast (fun _ => closedBall (p, u) r) (D.read P L) ∧
      ∀ b, Wing.Travel P C (Wing.join P L J.atom) b
        (fun i => D.place P L b i '' closedBall (p, u) r)

end Detect

/-- Wing estimates. Like all estimates on excursions or joins involving
atoms, the exponent D is absolute, but constants and starting depth can
depend on the fixed continuation or match. -/
structure Plant.Wings {d : ℕ} (P : Plant d) (k N D : ℕ) : Prop
    extends Wing.Estimates P k N D where
  hyper : Wing.Hyperbolic P k N D
  draw (J : Detect.Join d) (p : Param) : J.At P k p →
    ∃ Z : Detect.Draw d, Z.Valid P k N J p ∧ Z.Precise P D J p

def Wing.Contract : Prop :=
  ∀ C, ∃ D : ℕ, 0 < D ∧ ∀ {d} (_ : d = 2 ∨ d = 3) {P : Plant d} {k N},
    2 ≤ k → 4 ≤ N → P.Valid k N C → P.Fast → P.Wings k N D

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
