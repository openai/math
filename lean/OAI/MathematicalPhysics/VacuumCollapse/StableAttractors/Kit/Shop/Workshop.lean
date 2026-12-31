module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.RayPair
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.ThirdKitTangent
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board

/-!
# Placing the nominal wires

Here we specify the placement. The choice is by a single lottery:
both for bend motions and for pole variations, using tangent selection
on seven families of tests. Gets the choice out of the way, so we
can define the equipment. In `Lottery` we get the
genericity; in `Fits` we verify feasibility (the bends fit and the wire
restoration applies).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

set_option autoImplicit false

open Ep Ray Transmit

variable [Epoch]

@[expose] public section

section
variable [Cur]

/-! ## Coordinates

Spacetime wiggle room per bend; angular swivel controls indexed by edge.
The wire sending in epoch zero shares its settings with all copies.
We let slots run to index `N` inclusive as there are `N+1` edges, and add
a default address (ensure nonempty). Read at scale `cluster ^ 2`.
-/

abbrev N (p : Port) := (tempWire p).n

abbrev Slot := Port × ℕ
abbrev Channel := Fin 4 ⊕ Fin 2

open Classical in
def slots : Finset Slot :=
  insert default <| (board.ports.filter board.IsWire).biUnion fun p =>
    (Finset.range (N p + 1)).image (Prod.mk p)

abbrev Key := ↥slots × Channel
abbrev Dice := Key → ℝ

def addr (s : Slot) : ↥slots :=
  if h : s ∈ slots then ⟨s, h⟩ else ⟨default, Finset.mem_insert_self ..⟩

def readout {q : ℕ} (c : Fin q → Channel) (d : Dice) (s : Slot) : X q :=
  fun i => cluster ^ 2 * d (addr s, c i)

def wobble (d : Dice) (p : Port) (i : ℕ) : X 4 :=
  readout .inl d (p, i)

def swivel (d : Dice) (p : Port) : Seed :=
  fun i => readout .inr d (p, i)

/-! ## The moving polygon

The first and last bends are pins. Let the last pin move freely on
its gate ray. Backward from each bend, the previous one lies on
the past cone; we find its time by locating it on a transverse
curve: its own preliminary incoming ray translated by the wobble
(no translation for first pin). `Fit` asks for a coherent solution
with null links, also requiring proximity to the template.
-/

def template (p : Port) : Polygon :=
  (tempWire p).polygon stationI

def eye (l : Leg) : X 4 := l.event stationI
def come (l : Leg) : X 3 := face (l.before stationI).2
def go (l : Leg) : X 3 := face (l.sweep stationI 1).2
def vin (l : Leg) : X 4 := tangent stationI (eye l) (come l)
def vout (l : Leg) : X 4 := tangent stationI (eye l) (go l)

def base (p : Port) (i : ℕ) : Leg := (tempWire p).leg i

def nudge (i : ℕ) (b : X 4) : X 4 := if i = 0 then 0 else b

structure At (p : Port) (i : ℕ) (b x : X 4) (q : X 3) : Prop where
  unit : len q = 1
  dx : ‖x - eye (base p i)‖ ≤ cluster
  dq : ‖q - go (base p i)‖ ≤ cluster
  point : i + 1 < N p →
    x - nudge i b = land stationI (eye (base p i)) (come (base p i)) ((x - nudge i b) 0)
  last : i + 1 = N p →
    x 0 = eye (base p i) 0 + b 0 ∧
      x = land stationI (eye (base p i)) (go (base p i)) (x 0) ∧
      q = bearing stationI (eye (base p i)) (go (base p i)) (x 0)

structure Fit (p : Port) (w : ℕ → X 4) (P : Polygon) : Prop where
  loc (i) : i < N p → At p i (w i) (P.x i) (P.p i)
  edge (i) : i + 1 < N p → land stationI (P.x i) (P.p i) (P.t (i + 1)) = P.x (i + 1)

def jig (d : Dice) (p : Port) : Polygon :=
  Classical.epsilon (Fit p (wobble d p))

def model (d : Dice) (p : Port) : Wire :=
  restore p (jig d p) (swivel d p)

/-! ## Queries on a candidate placement

These will correspond to `Lens.leg`, `Cast.z`, etc., when the argument
`d` is our final choice `roll`.
-/

def atLens (d : Dice) (l : Lens) : Leg :=
  ((model d l.track).shift (mark l.epoch)).leg l.index

def loc (d : Dice) : Knot → X 4
  | .gate a j => gatePt a j
  | .bend l => (atLens d l).event stationI

def date (d : Dice) (k : Knot) : ℝ := loc d k 0

def launch (d : Dice) : Cast → Phase 3
  | .stem p _ => gateZ p
  | .probe a _ => probeZ a
  | .fan l θ => Ray.dir ((atLens d l).sweep stationI θ)
  | .rule l => Ray.dir (X.tail (loc d (.bend l)), (atLens d l).ruling stationI)

def picture (i : Cyl.Side) (d : Dice) (c : Cast) (t : ℝ) : X 4 :=
  event t (Cyl.through station.wide i (date d c.knot) t (launch d c))

def label (d : Dice) (c : Cast) : X 2 :=
  Passage.yLabel station.wideZoom (date d c.knot) (date d c.knot) (launch d c)

/-! ## What to test

Each error below ends with the nuisance argument. No need to bake
any validity bounds into these errors.

* Time separation of knots.
* Free null connection, including direction normalization.
* Cast meetings, either chart, using equal-time position.
* Inner chart meeting with additional nuisance: first ray origin's time.
  (To constrain that origin's motion as well, testing track intersections.)
* When allowing sweep on a cast, tune its fan parameter. Test
  inner meeting against such a cast.
* Angular label separation, allowing sweep.
-/

def errTime (a b : Knot) (d : Dice) (_ : X 0) : ℝ :=
  date d b - date d a

def errLink (a b : Knot) (d : Dice) (p : X 3) : ℝ × X 4 :=
  (len p - 1, land stationI (loc d a) p (date d b) - loc d b)

def errSpot (i : Cyl.Side) (a b : Cast) (d : Dice) (t : ℝ) : X 4 :=
  picture i d a t - picture i d b t

def errWalk (a b : Cast) (d : Dice) (q : ℝ × ℝ) : X 4 × ℝ :=
  (errSpot .inner a b d q.1, date d a.knot - q.2)

def tune : Cast → ℝ → Cast
  | .fan l _, θ => .fan l θ
  | c, _ => c

def errSweep (a b : Cast) (d : Dice) (q : ℝ × ℝ) : X 4 :=
  errSpot .inner a (tune b q.2) d q.1

def errDeep (a b : Cast) (d : Dice) (θ : ℝ) : X 2 :=
  let c := tune b θ
  let r := Wedge.depth rates (date d c.knot) (date d a.knot)
  label d a - Wedge.adil rates r (label d c)

/-! ## Which tests

Test where the sending epoch (`mark j`) plus the preliminary date
is in the window `[a, b]` padded by `Δ`. For the tangent selection
we use one fixed window; thus only boundedly many copies per bend.

No need to test only valid indices here. But we do restrict
fan parameter (when not a nuisance) to endpoints to keep the number
of tests down.
-/

def epochs (v a b : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(a - v) / Δ - 1⌉ ⌊(b - v) / Δ + 1⌋

def gallery (a b : ℝ) : Finset Lens :=
  slots.biUnion fun i =>
    (epochs ((template i.1).t i.2) a b).image (Lens.mk i.1 i.2)

abbrev exhibits := gallery (-(2 * Δ)) (2 * Δ)
abbrev gateSlots := epochs gateTime (-(2 * Δ)) (2 * Δ)

def knots : Finset Knot :=
  exhibits.image Knot.bend ∪ (board.gates ×ˢ gateSlots).image (Function.uncurry Knot.gate)

open Classical in
def casts : Finset Cast :=
  exhibits.image Cast.rule ∪
  (exhibits ×ˢ {0, 1}).image (Function.uncurry Cast.fan) ∪
  (board.gates ×ˢ gateSlots).image (Function.uncurry Cast.probe) ∪
  (board.ports ×ˢ gateSlots).image (Function.uncurry Cast.stem)

end

/-! ## Deciding the placement -/

/-- Tangent test on pairs from a set; nuisance space `T` of dimension `m`. -/
def Test {A T E : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
    (m : ℕ) (I : ℋ (Finset A)) (err : ℋ (A → A → Dice → T → E)) (d : ℋ Dice) : Prop :=
  K.Tangent m (I ×ˢ I) (fun ij d t => ‖err ij.1 ij.2 d t‖) d

structure Lucky (d : ℋ Dice) : Prop where
  ball : Ev (‖d‖ ≤ 1)
  time : Test 0 knots errTime d
  link : Test 3 knots errLink d
  spot (i) : Test 1 casts (errSpot i) d
  walk : Test 2 casts errWalk d
  sweep : Test 2 casts errSweep d
  deep : Test 1 casts errDeep d

end

/-- Selected seed, the dice for our nominal wire assignment. -/
public def roll : ℋ Dice :=
  @Classical.epsilon (ℋ Dice) ⟨fun [_] => 0⟩ Lucky

public theorem roll_spec (h : ∃ d : ℋ Dice, Lucky d) : Lucky roll :=
  Classical.epsilon_spec h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop
