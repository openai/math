module

public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

open Filter

structure Atom (d : ℕ) where
  src : EpochCut
  dst : EpochCut
  map : Arr d
  core : Set (Loc d)

/-- Coordinates attached to a cut; change `push` from anchor to physical cut. -/
structure Anchor (d : ℕ) where
  cut : EpochCut
  prim : Prim d
  push : Arr d

/-- Always recorded in physical (forward) order. -/
structure Trip (d : ℕ) where
  src : Anchor d
  dst : Anchor d
  word : List (Atom d)

variable {d : ℕ}

def Atom.Valid (a : Atom d) : Prop :=
  IsCompact a.core ∧ ∀ x ∈ a.core, a.map.Reg (epochPrim d) (epochPrim d) x

def Anchor.Reg (A : Anchor d) (x : Loc d) : Prop :=
  A.push.Reg A.prim (epochPrim d) x

def Anchor.base (d : ℕ) (c : EpochCut) : Anchor d := ⟨c, epochPrim d, 1⟩

namespace Trip

variable (T : Trip d)

/-- Prefix including source change to physical cut. -/
def pref (n : ℕ) : Arr d :=
  ((T.word.take n).reverse.map Atom.map).prod * T.src.push

/-- Whole arrow in anchor coordinates. -/
def go : Arr d := T.dst.push⁻¹ * T.pref T.word.length

/-- Cut after a prefix. -/
def cut (n : ℕ) : EpochCut :=
  ((T.word.take n).getLast?.map Atom.dst).getD T.src.cut

def start : Bool → Anchor d
  | false => T.src
  | true => T.dst

def finish : Bool → Anchor d
  | false => T.dst
  | true => T.src

/-- The trip map, inverted if `rev`. -/
def map : Bool → Arr d
  | false => T.go
  | true => T.go⁻¹

def nil (A : Anchor d) : Trip d := ⟨A, A, []⟩

/-- Specify oriented ends; word still always in physical order. -/
def oriented (rev : Bool) (A B : Anchor d) (w : List (Atom d)) : Trip d :=
  if rev then ⟨B, A, w⟩ else ⟨A, B, w⟩

def append (S : Trip d) : Trip d := ⟨T.src, S.dst, T.word ++ S.word⟩

/-- First T then S, both run in direction `rev`. -/
def concat (rev : Bool) (S : Trip d) : Trip d :=
  if rev then S.append T else T.append S

inductive Stop
  | source | mark (n : ℕ) | target

def node : Stop → Arr d
  | .source => 1
  | .mark n => T.pref n
  | .target => T.go

def between (i j : Stop) : Arr d := T.node j * (T.node i)⁻¹

def prim : Stop → Prim d
  | .source => T.src.prim
  | .mark _ => epochPrim d
  | .target => T.dst.prim

/-- Valid trip with these ends. Physical direction. -/
structure Forward (x y : Loc d) : Prop where
  eval : T.go.eval x = y
  src : T.src.Reg x
  dst : T.dst.Reg y
  valid : ∀ a ∈ T.word, a.Valid
  chain : ∀ {n a}, T.word[n]? = some a → T.cut n = a.src
  core : ∀ {n a}, T.word[n]? = some a → (T.pref n).eval x ∈ a.core
  close : T.cut T.word.length = T.dst.cut

def Hit : Bool → Loc d → Loc d → Prop
  | false, x, y => T.Forward x y
  | true, x, y => T.Forward y x

/-- Analytic costs uniformly between any two stops and for gauges there.
Point `x` is always at source. -/
structure Cost (x : Loc d) (r M : ℝ) : Prop where
  length : (T.word.length : ℝ) ≤ M
  eval (i j) : ABound r (T.between i j).eval ((T.node i).eval x) M
  K (i j) : ABound r (T.between i j).K ((T.node i).eval x) M
  scale (i) : ABound r (T.prim i).scale x.1 M
  invScale (i) : ABound r (fun p => ((T.prim i).scale p)⁻¹) x.1 M
  wt (i) : ‖(T.prim i).wt‖ ≤ M

/-- Trips in a family with bounded power cost (buffers implicit in analytic
bounds only; widen input sets separately if physical buffers required).
Does not require nonempty words; assert that separately when needed. -/
structure Safe {ι : Type*} (pool : Atom d → Prop) (τ : ι → ℝ) (k : ℕ)
    (l : Filter ι) (t : ι → Trip d) (rev : Bool) (x y : ι → Loc d) : Prop where
  unit : ∀ᶠ i in l, τ i ∈ Set.Ioc 0 1
  hit : ∀ᶠ i in l, (t i).Hit rev (x i) (y i)
  stock : ∃ s : Set (Atom d), s.Finite ∧ (∀ a ∈ s, pool a) ∧
    ∀ᶠ i in l, ∀ a ∈ (t i).word, a ∈ s
  cost : ∃ δ > 0, ∃ C > 0, ∀ᶠ i in l,
    (t i).Cost (if rev then y i else x i) (δ * τ i ^ k) (C * (τ i ^ k)⁻¹)

end Trip
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Slim trips

A variant of the `Safe` bounds. Sharper in radii and costs, but only for
prefixes and in **one** direction (toward root in the case of a link).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

open Filter

variable {d : ℕ}

/-- Start node in a specified direction. -/
def origin : Bool → Stop
  | false => .source
  | true => .target

/-- Prefix in a specified direction. -/
def toStop (T : Trip d) (rev : Bool) (s : Stop) : Arr d :=
  T.between (origin rev) s

/-- Bounds on prefixes starting at `x`, and on gauges at every stop.
`M` is the bound on the **reduced** maps; `B` on everything else. -/
structure Fee (T : Trip d) (rev : Bool) (x : Loc d) (r M B : ℝ) : Prop where
  length : (T.word.length : ℝ) ≤ B
  eval (i) : ABound r (T.toStop rev i).eval x M
  K (i) : ABound r (T.toStop rev i).K x B
  scale (i) : ABound r (T.prim i).scale x.1 B
  invScale (i) : ABound r (fun p => ((T.prim i).scale p)⁻¹) x.1 B
  wt (i) : ‖(T.prim i).wt‖ ≤ B

/-- Uniform bounds on a **fixed** analytic tube; `k` is the exponent for
length, K and gauges. Reduced maps uniformly bounded there, even for all
the physical prefixes, with no power loss. -/
structure Slim {ι : Type*} (pool : Atom d → Prop) (τ : ι → ℝ) (k : ℕ)
    (l : Filter ι) (t : ι → Trip d) (rev : Bool) (x y : ι → Loc d) : Prop where
  unit : ∀ᶠ i in l, τ i ∈ Set.Ioc 0 1
  hit : ∀ᶠ i in l, (t i).Hit rev (x i) (y i)
  stock : ∃ s : Set (Atom d), s.Finite ∧ (∀ a ∈ s, pool a) ∧
    ∀ᶠ i in l, ∀ a ∈ (t i).word, a ∈ s
  cost : ∃ r > 0, ∃ C > 0, ∀ᶠ i in l, (t i).Fee rev (x i) r C (C * (τ i ^ k)⁻¹)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

/-!
## Physical atoms

To read an itinerary as an actual orbit, start at the physical point of the
first cut (apply the anchor at the start of the trip, then `here`).
Take each atom in turn; rotate the states of its passage by the cumulative
yaw so far in the atom list (no anchor corrections in that sum). Then
the passages fit together. Positive time throughout; distinct cuts here need
not be disjoint geometric sections. A nonempty trip has positive duration.

The cuts for estimates along itineraries are these ordinary transverse cuts:
the atom boundaries, including both trip endpoints. A finite pool of atoms
with compact cores suffices in each estimate. A single atom may already be
a very long passage (fixed when going to deeper levels).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Triple
open scoped Topology

variable {d : ℕ}

/-- Physical meaning at one input (real longitude increment, signed time). -/
structure OnOrbit (src dst : EpochCut) (x y : Loc d) (T L : ℝ) : Prop where
  params : y.1 = x.1
  start : src.At x
  finish : dst.At y
  pass : Split.A.Pass x.1.mass T (src.here x)
    (mapPt (azimuth d L) (dst.here y))

def Arr.NCAt (A : Arr d) (x : Loc d) : Prop :=
  NC.NCAt (fun y => (A.f y, A.K y)) x

def Atom.duration (a : Atom d) : Loc d → ℝ := a.map.clock (epochPrim d)

def Atom.yaw (a : Atom d) : Loc d → ℝ := a.map.yaw (epochPrim d)

/-- A legitimate atom. In the cut gauge (not the anchor gauge), clock gives
physical duration and yaw gives the change of longitude. -/
structure Atom.Legit (a : Atom d) : Prop where
  valid : a.Valid
  nc : ∀ x ∈ a.core, a.map.NCAt x
  positive : ∀ x ∈ a.core, 0 < a.duration x
  physical : ∀ x ∈ a.core, ∀ᶠ y in 𝓝 x,
    OnOrbit a.src a.dst y (a.map.eval y) (a.duration y) (a.yaw y)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Obtaining an atom from an orbit

These properties can be used not only for the root passages themselves but
also for continuing further at either end (positive time for an atom).
No effective time bound or explicit choice of continuation is necessary.
The implicit local branch may depend on finite hints.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Set Bornology
open scoped Topology

/-- Properties of physical passages. -/
structure PassageAPI (d : ℕ) : Prop where
  /-- Bridge to the `Hop` convention. -/
  iff_hop {c k : EpochCut} {x y : Loc d} {t l : ℝ}
      (hx : c.At x) (hy : k.At y) (hp : y.1 = x.1) :
    OnOrbit c k x y t l ↔ Hop x.1.mass (-1/2) (c.station x) (k.station y) (t,l)
  reverse {c k : EpochCut} {x y : Loc d} {t l : ℝ} :
    OnOrbit c k x y t l → OnOrbit k c y x (-t) (-l)
  /-- A positive passage belongs to a legitimate atom.
  Nearby passages have to be on this branch. -/
  atom {c k : EpochCut} {x y : Loc d} {t l : ℝ}
      (h : OnOrbit c k x y t l) (pos : 0 < t) :
    ∃ a : Atom d, a.Legit ∧ a.src = c ∧ a.dst = k ∧ x ∈ interior a.core ∧
      ∀ᶠ z in 𝓝 (x,y,t,l), OnOrbit c k z.1 z.2.1 z.2.2.1 z.2.2.2 →
        a.map.eval z.1 = z.2.1 ∧ a.duration z.1 = z.2.2.1 ∧ a.yaw z.1 = z.2.2.2
  /-- Recognition of lifts. -/
  lift {c k : EpochCut} {A : Arr d} {x : Loc d} {t l : Loc d → ℝ}
      (hc : ContinuousAt A.f x) (ht : ContinuousAt t x) (hl : ContinuousAt l x)
      (h : ∀ᶠ z in 𝓝 x, OnOrbit c k z (A.eval z) (t z) (l z) ∧
        A.K z = t z - z.1.1 * l z) :
    A.Reg (epochPrim d) (epochPrim d) x ∧ A.NCAt x ∧
      ∀ᶠ z in 𝓝 x, A.clock (epochPrim d) z = t z ∧ A.yaw (epochPrim d) z = l z
  /-- Arbitrary global-permutation extension. -/
  perm (f : PC d → PC d) (s : Set (PC d)) (hi : InjOn f s)
      (hs : IsBounded s) (hf : IsBounded (f '' s)) :
    ∃ e : Equiv.Perm (PC d), EqOn e f s

def PassageSpec : Prop := ∀ {d}, d=2 ∨ d=3 → PassageAPI d

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-!
## Random access to a trip (§ Parallel)

The parallel part of the installation states NC evaluation even at an arbitrary
intermediate atom boundary of a trip; the trip may be exponentially long in
the depth. See `RunsR` and `Runs` (numerical and discrete evaluation, respectively;
precision: arbitrary polynomial bits). We state it here in compositional
form allowing the context to specify the size `n` and operands and asking that
the depth be polynomial in `n`.

* `Trip.RunsAt` gives all the answers (length, letter by index, maps, scalar
  lifts) in NC, including both endpoints. Routed queries at random-access indices
  are quantified also over contexts with extra operands (`Ext`).
* `Trip.RunsDir` is the oriented version.
* `Trip.FastOn` is the uniform algorithmic statement for a family indexed
  by depth on specified domains. These algorithms also work backwards: to
  solve for the input when the output is given, on the promise that the (unique)
  input lies in the domain.

These are *computational* statements; regularity, domain buffers, cost estimates
and finite letter pools come separately (compare `Trip.Safe`). Values here;
for jets one uses finite differences on smaller domains.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Filter NC

variable {d : ℕ} {α : Type}

namespace Trip

/-- Answers for one prefix index, on a given trip and physical input. The index
can exceed the length (`pref` clamps at the last physical output). -/
structure Query (C : Ctx α) (T : α → Trip d) (x : α → Loc d) (i : α → ℕ) : Prop where
  letter (A : Atom d) : Runs .nc C (fun a => (T a).word[i a]? = some A)
  eval : RunsR .nc C (fun a => ((T a).pref (i a)).eval (x a))
  K : RunsR .nc C (fun a => ((T a).pref (i a)).K (x a))

/-- NC outputs at one trip (in a context). Oriented physically forward.
Use with a fixed finite letter pool, so querying equality to any fixed atom suffices. -/
structure RunsAt (C : Ctx α) (T : α → Trip d) (x y : α → Loc d) : Prop where
  eq_go : ∀ᶠ a in C.l, (T a).go.eval (x a) = y a
  left : RunsR .nc C x
  right : RunsR .nc C y
  K : RunsR .nc C (fun a => (T a).go.K (x a))
  length : Runs .nc C (fun a => (T a).word.length)
  each ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄ ⦃i : β → ℕ⦄ (h : Ext C D p)
    (hi : Runs .nc D i) : Query D (fun b => T (p b)) (fun b => x (p b)) i

/-- Oriented NC outputs. `x` given at `start rev`. -/
def RunsDir (C : Ctx α) (T : α → Trip d) (rev : Bool) (x : α → Loc d) : Prop :=
  let y a := ((T a).map rev).eval (x a)
  if rev then RunsAt C T y x else RunsAt C T x y

/-- Trip algorithm, either endpoint supplied. The domain is on the `start rev` side. -/
def FastOn (T : ℕ → Trip d) (rev : Bool) (s : ℕ → Set (Loc d)) : Prop :=
  ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃i : β → ℕ⦄ ⦃x : β → Loc d⦄,
    Runs .nc C i → C.Poly i →
    (RunsR .nc C x ∨ RunsR .nc C (fun a => ((T (i a)).map rev).eval (x a))) →
    (∀ᶠ a in C.l, x a ∈ s (i a)) →
    RunsDir C (fun a => T (i a)) rev x

end Trip

/-- Uniform NC for real data indexed by depth. -/
def DepthNC {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    (f : ℕ → E → F) (s : Set E) : Prop :=
  ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃i : β → ℕ⦄ ⦃x : β → E⦄,
    Runs .nc C i → C.Poly i → RunsR .nc C x → (∀ᶠ a in C.l, x a ∈ s) →
    RunsR .nc C (fun a => f (i a) (x a))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
